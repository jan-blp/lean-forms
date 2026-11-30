module

public import Forms.ExampleForms.Registry
public import Tests.FreshId
public import Tests.Fetch
public import Tests.Combobox
public meta import Forms.Model.Lookup.Theorems

public section
namespace Tests.LookupCandidates
open Lean Forms.Model Forms.Runtime Forms.ExampleForms

private def check (message : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {message}")
  IO.println s!"PASS {message}"

private def control
  {α β : Type}
  (form : Component [] α β)
  (state : ModelForm.State form)
  (label : String)
  : IO Display.Control := do
  let some control := (ModelForm.snapshot form state).controls.find? (·.label == label)
    | throw (IO.userError s!"FAIL no control {label}")
  return control

private abbrev State := ModelForm.State BusinessPartners.form

private def execute
  (state : State)
  (event : ModelForm.Event BusinessPartnerSelection.Raw)
  : IO State :=
  IO.ofExcept
    (ModelForm.execute (model := BusinessPartnerSelection) BusinessPartners.form state event)

private def snapshot (state : State) := ModelForm.snapshot BusinessPartners.form state

private def partner (state : State) : IO Combobox.Found :=
  Combobox.find (snapshot state).view "Business partner"

private def reference (id : String) : Reference String := { id, displayText := "" }

private def choose (state : State) (id : String) : IO State := do
  execute state
    (.apply (← partner state).choice.key (some (.text (Combobox.wire (reference id)))))

private def type (state : State) (text : String) : IO State := do
  execute state (.apply (← partner state).search.key (some (.text text)))

private def settle (state : State) : IO State :=
  state.outbox.foldlM (init := state) fun state effect => match effect with
    | .fetch fetch =>
      execute state
        (.loaded fetch ((BusinessPartners.serve fetch.request).elim (.error "Not found.") .ok))
    | .submit
    | .call _
    | .focus _ => pure state

private def blockedBy (state : State) : IO (Option String) := do
  let submitted ← execute state .submit
  if submitted.outbox.any (· == .submit) then return none
  match submitted.ui.notice with
  | .error message => return some message
  | .info message => throw (IO.userError s!"FAIL submit neither sent nor refused: {message}")

private def answer
  (state : State)
  (request : HttpRequest)
  (response : Except String Json)
  : IO State := do
  execute state (.loaded (← pendingFetch state request) response)

structure Restricted where
  partner : Option (Reference String)
  locked : Bool
  deriving FormModel

private def restrictedForm : Component [] Restricted.Raw :=
  .group "Restricted" [
    .field path[Restricted.Field.locked] "Locked" .checkbox,
    .lookup path[Restricted.Field.partner] "Business partner"
      (.const (Api.source BusinessPartnersEndpoint.search))
      (.checked (.const (Api.source BusinessPartnersEndpoint.candidate))
        { inputs := inputs[path[Restricted.Field.locked]]
          run := fun locked candidate =>
            if locked then .disabled "Selection is locked."
            else BusinessPartners.availability candidate })]

def run : IO Unit := do
  let results ← IO.ofExcept
    ((LookupResults.select BusinessPartners.candidates (fun _ => True) 5).mapError toString)
  let decoded ← IO.ofExcept
    (fromJson? (α := LookupResults String BusinessPartnerData) (toJson results))
  check "CandidatePayloadRoundtrip" (decoded.found == results.found)
  let some candidate := results.found.head? | throw (IO.userError "FAIL missing candidate")
  let duplicate := { candidate with details := { candidate.details with status := .active } }
  check "CandidateDuplicateIdsIgnorePayload"
    ((LookupResults.select [candidate, duplicate] (fun _ => True) 0).isOk |> not)
  check "CandidateDuplicateJsonRejected"
    ((fromJson? (α := LookupResults String BusinessPartnerData) (Json.mkObj [
      ("found", toJson [candidate, duplicate]), ("more", toJson false)])).isOk |> not)
  let definition :=
    FormDefinition.ofModel BusinessPartnerSelection BusinessPartners.form BusinessPartners.initial
  let (opened, _) ← IO.ofExcept (definition.openState (toJson BusinessPartners.initial) supply)
  let early ← choose opened "barcelona"
  check "CandidateChooseBeforeLoadingRejected" ((snapshot early).ui.rejection.isSome)
  let found ← settle opened
  check "CandidateDisabledReasonProjected"
    ((← partner found).choice.input.options.map (·.disabledReason) ==
      [some "Account is blocked.", none, some "Account is closed.", none,
        some "Account is blocked."])
  let wire := (snapshot found).toWire "business-partners" "test" "/api/submit"
  check "CandidatePayloadNotSentToReact" (!(toJson wire.view).compress.contains "VAT-200")
  let rejected ← choose found "alpine"
  check "CandidateForgedDisabledChoiceRejected"
    ((snapshot rejected).ui.rejection ==
      some (toString (InvocationError.disabledBranch (Combobox.wire (reference "alpine"))
        "Account is blocked.")) &&
      rejected.value.partner.isNone)
  let chosen ← choose found "barcelona"
  check "CandidateChooseStoresOnlyReference"
    (chosen.value.partner == some { id := "barcelona", displayText := "Barcelona Office" } &&
      toJson chosen.value == Json.mkObj [
        ("partner", Json.mkObj [("id", "barcelona"), ("displayText", "Barcelona Office")])])
  let rejected ← choose chosen "girona"
  check "CandidateDisabledChoicePreservesSelection"
    (rejected.value.partner == chosen.value.partner && (snapshot rejected).ui.rejection.isSome)
  let byVat ← settle (← type chosen "VAT-400")
  let byVat ← choose byVat "vic"
  check "CandidateSearchUsesTypedPayload" (byVat.value.partner.map (·.id) == some "vic")
  let barcelona := Api.request BusinessPartnersEndpoint.candidate "barcelona"
  let picked ← choose found "barcelona"
  check "CandidateCheckBlocksWhileLoading"
    ((← partner picked).choice.input.check == .checking &&
      (← blockedBy picked) == some "Checking the selection…")
  check "CandidateCheckedChoiceSubmits" ((← blockedBy (← settle picked)) == none)
  let narrowed ← type picked "alp"
  let narrowed ← answer narrowed (Api.request BusinessPartnersEndpoint.search "alp")
    ((BusinessPartners.serve (Api.request BusinessPartnersEndpoint.search "alp")).elim
      (.error "Not found.") .ok)
  let some office := BusinessPartners.candidates.find? (·.reference.id == "barcelona")
    | throw (IO.userError "FAIL missing barcelona")
  let meanwhile ← answer narrowed barcelona
    (.ok (toJson { office with details := { office.details with status := .blocked "Blocked." } }))
  check "CandidateCheckBlocksUnlistedDisabledChoice"
    ((← partner meanwhile).options == ["Alpine Supplies"] &&
      (← blockedBy meanwhile) == some "Blocked." &&
      (← partner meanwhile).choice.messages.any (·.text == "Blocked."))
  let offline ← answer picked barcelona (.error "offline")
  check "CandidateCheckFailureBlocks"
    ((← blockedBy offline) == some "Could not check the selection: offline")
  let some vic := BusinessPartners.candidates.find? (·.reference.id == "vic")
    | throw (IO.userError "FAIL missing vic")
  let swapped ← answer picked barcelona (.ok (toJson vic))
  check "CandidateCheckRejectsAnotherCandidate"
    ((← blockedBy swapped) ==
      some "Could not check the selection: The server returned another candidate.")
  let unmatched ← settle (← type found "nothing matches this")
  let stale ← choose unmatched "barcelona"
  check "CandidateUnlistedChoiceRejected" ((snapshot stale).ui.rejection.isSome)

  let initial : Restricted.Raw := { partner := none, locked := false }
  let definition := FormDefinition.ofModel Restricted restrictedForm initial
  let (opened, _) ← IO.ofExcept (definition.openState (toJson initial) supply)
  let execute state event :=
    IO.ofExcept (ModelForm.execute (model := Restricted) restrictedForm state event)
  let request := Api.request BusinessPartnersEndpoint.search ""
  let found ← execute opened (.loaded (← pendingFetch opened request) (.ok (toJson results)))
  let choice := (← Combobox.find (ModelForm.snapshot restrictedForm found).view
    "Business partner").choice
  let locked ← execute found
    (.apply (← control restrictedForm found "Locked").key (some (.boolean true)))
  let barcelona := Combobox.wire (reference "barcelona")
  let rejected ← execute locked (.apply choice.key (some (.text barcelona)))
  check "CandidateAvailabilityReevaluated"
    ((ModelForm.snapshot restrictedForm rejected).ui.rejection ==
      some (toString (InvocationError.disabledBranch barcelona "Selection is locked.")) &&
      rejected.value.partner.isNone)

end Tests.LookupCandidates
