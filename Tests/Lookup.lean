module

public import Forms.ExampleForms.Registry
public import Tests.FreshId
public import Tests.Fetch
public import Tests.Combobox
public meta import Forms.Model.Lookup.Theorems

public section
namespace Tests.Lookup
open Lean Forms.Model Forms.Runtime Forms.ExampleForms

private def check (message : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {message}")
  IO.println s!"PASS {message}"

private abbrev State := ModelForm.State Delivery.form

private def execute (state : State) (input : ModelForm.Event Delivery.Raw) : IO State :=
  IO.ofExcept (ModelForm.execute (model := Delivery) Delivery.form state input)

private def snapshot (state : State) : ModelForm.Snapshot Delivery.Raw :=
  ModelForm.snapshot Delivery.form state

private def control (state : State) (label : String) : IO Display.Control := do
  let some control := (snapshot state).controls.find? (·.label == label)
    | throw (IO.userError s!"FAIL no control {label}")
  return control

private def fetches (state : State) : List HttpRequest :=
  state.outbox.filterMap fun
    | .fetch fetch => some fetch.request
    | .submit
    | .call _
    | .focus _ => none

private def settle (state : State) : IO State :=
  (fetches state).foldlM (init := state) fun state request => do
    execute state (.loaded (← pendingFetch state request)
      ((Delivery.serve request).elim (.error "Not found.") .ok))

private def combobox (state : State) (label : String) : IO Combobox.Found :=
  Combobox.find (snapshot state).view label

private def type (state : State) (label : String) (text : String) : IO State := do
  execute state (.apply (← combobox state label).search.key (some (.text text)))

private def choose
  {Key : Type}
  [ToJson Key]
  (state : State)
  (label : String)
  (reference : Reference Key)
  : IO State := do
  let choice := (← combobox state label).choice
  execute state (.apply choice.key (some (.text (Combobox.wire reference))))

private def countries (text : String) : HttpRequest :=
  Api.request DeliveryEndpoint.countries ({ text := Delivery.searchText text } : CountrySearch)

private def germany : Reference Country := ⟨.germany, "Germany"⟩

private def germanyCandidate := LookupCandidate.ofReference germany

example :
    (LookupResults.select [germanyCandidate, germanyCandidate] (fun _ => True) 1).map (·.found) =
    .error .duplicateKeys := by
  simp [LookupResults.select, germanyCandidate, germany, LookupCandidate.ofReference,
    LookupCandidate.wireKey, Reference.wireKey, Except.map]

example :
    (LookupResults.select [germanyCandidate] (fun _ => True) 1).map (·.found) =
      .ok [germanyCandidate] := by
  simp [LookupResults.select, germanyCandidate, germany, LookupCandidate.ofReference,
    LookupCandidate.wireKey, Reference.wireKey, Except.map]

example :
    (LookupResults.select [germanyCandidate] (fun _ => True) 0).map (·.more) = .ok true := by
  simp [LookupResults.select, germanyCandidate, germany, LookupCandidate.ofReference,
    LookupCandidate.wireKey, Reference.wireKey, Except.map]

def run : IO Unit := do
  check "LookupDuplicateIdsRejected"
    (fromJson? (α := LookupResults Country Unit) (Json.mkObj [
      ("found", toJson [germanyCandidate,
        LookupCandidate.ofReference { germany with displayText := "Deutschland" }]),
      ("more", toJson false)]) |>.isOk |> not)
  let definition := FormDefinition.ofModel Delivery Delivery.form Delivery.initial
  let (opened, _) ← IO.ofExcept (definition.openState (toJson Delivery.initial) supply)
  let opened : State := opened
  check "LookupOpeningFetchesEmptySearch" (fetches opened == [countries ""])
  let opened ← settle opened
  check "LookupDependentDisabled" (← combobox opened "City").choice.disabled
  let searching ← type opened "Country" "an"
  check "LookupSearchFetches" (fetches searching == [countries "an"])
  let loading ← combobox searching "Country"
  check "LookupLoadingShown" (loading.options.isEmpty && loading.notes == ["Searching…"])
  let found ← settle searching
  check "LookupMatchesShown"
    ((← combobox found "Country").options == ["Germany", "France", "Netherlands", "Switzerland"])
  let all ← type found "Country" ""
  let allShown ← combobox all "Country"
  check "LookupMoreShown"
    ((fetches all).isEmpty && allShown.options.length == 5 &&
      allShown.notes == ["Keep typing to narrow the list."])
  let italy : Reference Country := ⟨.italy, "Italy"⟩
  let unlisted ← choose found "Country" italy
  check "LookupUnlistedRejected"
    ((snapshot unlisted).ui.rejection ==
      some (toString (InvocationError.unavailableBranch (Combobox.wire italy))))
  let chosen ← choose found "Country" germany
  check "LookupChooseStores"
    (chosen.value.country == some germany &&
      (← combobox chosen "Country").choice.input.selected == Combobox.wire germany)
  let reset ← type chosen "Country" ""
  check "LookupResetSearchKeepsChoice" (reset.value.country == some germany)
  let other ← settle (← type chosen "Country" "cat")
  let otherShown ← combobox other "Country"
  check "LookupChosenShownWhileSearching"
    (other.value.country == some germany && otherShown.picked == some "Germany" &&
      otherShown.options == ["Catalonia"])
  let again ← type other "Country" "an"
  check "LookupRevisitIsCached" ((fetches again).isEmpty &&
    (← combobox again "Country").options == ["Germany", "France", "Netherlands", "Switzerland"])
  check "LookupDependencyInRequest"
    (fetches chosen ==
      [Api.request DeliveryEndpoint.cities ({ country := .germany, text := none } : CitySearch)])
  let cities ← settle chosen
  check "LookupDependentMatches"
    ((← combobox cities "City").options == ["Berlin", "Hamburg", "Munich"])
  let berlin : Reference String := { id := "BER", displayText := "Berlin" }
  let pickedCity ← choose cities "City" berlin
  let searchingCountry ← type pickedCity "Country" "an"
  check "LookupSearchPreservesDependentValue" (searchingCountry.value.city == some berlin)
  let sameCountry ← choose searchingCountry "Country" germany
  check "LookupSameCountryPreservesCity" (sameCountry.value.city == some berlin)
  let cataloniaResults ← settle (← type pickedCity "Country" "cat")
  let catalonia : Reference Country := { id := .catalonia, displayText := "Catalonia" }
  let changedCountry ← choose cataloniaResults "Country" catalonia
  check "LookupCountryChangeClearsCity"
    (changedCountry.value.country == some catalonia && changedCountry.value.city.isNone)
  let clearedCountry ← execute pickedCity (.apply (← control pickedCity "Clear").key none)
  check "LookupCountryClearClearsCity"
    (clearedCountry.value.country.isNone && clearedCountry.value.city.isNone &&
      (← combobox clearedCountry "City").choice.disabled)
  let failed ← execute searching
    (.loaded (← pendingFetch searching (countries "an")) (.error "offline"))
  check "LookupFailureShown" ((← combobox failed "Country").notes == ["Could not search: offline"])
  let duplicated ← execute searching
    (.loaded (← pendingFetch searching (countries "an")) (.ok (Json.mkObj [
    ("found", toJson [germanyCandidate, germanyCandidate]),
    ("more", toJson false)])))
  check "LookupDuplicateResponseFails"
    ((← combobox duplicated "Country").notes.any (·.startsWith "Could not search:"))
  check "LookupNonOptionIsClientBug"
    (match ModelForm.execute (model := Delivery) Delivery.form opened
        (.apply (← combobox opened "Country").choice.key (some (.boolean true))) with
    | .error message => message == "Expected an option."
    | .ok _ => false)

end Tests.Lookup
