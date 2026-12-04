module

public import Forms.ExampleForms.Person
public import Forms.Runtime.ServerForm
public import Forms.ExampleForms.Receipts.Server
public import Forms.ExampleForms.ServerRegistry
public import Tests.FreshId

public section
namespace Tests.ServerForm
open Lean Forms.Runtime Forms.ExampleForms Forms.Model

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {name}")
  IO.println s!"PASS {name}"

private def alreadySubmitted (raw : Receipts.Raw) : List Bool :=
  raw.receipts.values.map (·.alreadySubmitted.value)

private def repeated : Receipts.Raw :=
  ⟨.numbered [⟨"R-1", ⟨false⟩⟩, ⟨"R-2", ⟨false⟩⟩, ⟨"R-1", ⟨false⟩⟩]⟩

example : (ModelForm.validationErrors (model := Receipts) repeated).map (·.targets) = [
    .locations [.field "receipts", .item firstId, .field "number"]
      [[.field "receipts", .item thirdId, .field "number"]]] := by
  decide

private def rejection : Except Feedback.ServerError Json → Option (List Feedback.ValidationError)
  | .ok _ => none
  | .error (.invalidRequest _) => none
  | .error (.validation first rest) => some (first :: rest)

private def submission (fingerprint : String) (value : Person.Raw) : Json :=
  toJson ({ form := "person", fingerprint, value } : Submission Person.Raw)

def run : IO Unit := do
  let server : ServerForm := {
    form := { definition := .ofModel Person Person.form Person.initial, submitUrl := uri!"/api/submit" }
    State := IO.Ref Nat
    init := IO.mkRef 0
    store := fun stores (value : Person.Raw) => do
      stores.modify (· + 1)
      pure { value with name := "Stored" } }
  let stores : IO.Ref Nat ← server.init
  let submit fingerprint value :=
    (server.submit stores "person" "current" (submission fingerprint value)).run
  let stale ← submit "old" Person.initial
  let invalid ← submit "current" { Person.initial with name := "" }
  check "RejectedSubmissionsAreNotStored"
    (stale matches .error (.invalidRequest _) && invalid matches .error (.validation ..) &&
      (← stores.get) == 0)
  let stored ← submit "current" Person.initial
  check "SubmitAnswersWithTheStoredDocument"
    ((stored.toOption.bind fun saved => (saved.getObjValAs? Person.Raw "value").toOption).map
      (·.name) == some "Stored" && (← stores.get) == 1)

  let state ← Receipts.ServerState.init
  let receipt : Receipt.Raw := ⟨"R-1", ⟨false⟩⟩
  let first : Collection Receipt.Raw := { entries := [{ id := firstId, value := receipt }] }
  let copy : Collection Receipt.Raw := { entries := [{ id := secondId, value := receipt }] }
  let submitted ← Receipts.serverCheck state ⟨first⟩
  let resubmitted ← Receipts.serverCheck state ⟨first⟩
  let replaced ← Receipts.serverCheck state ⟨copy⟩
  check "OnlyNumbersClaimedOutsideTheSubmissionWereAlreadySubmitted"
    (alreadySubmitted submitted == [false] && alreadySubmitted resubmitted == [false] &&
      alreadySubmitted replaced == [true])

  let some partners := serverForms.lookup "business-partners"
    | throw (IO.userError "FAIL no business-partners server")
  let state ← partners.init
  let submitPartner (id : String) := do
    let value : BusinessPartnerSelection.Raw := { partner := some { id, displayText := id } }
    let submission : Submission BusinessPartnerSelection.Raw :=
      { form := "business-partners", fingerprint := "current", value }
    rejection <$> (partners.submit state "business-partners" "current" (toJson submission)).run
  let onPartner (message : String) : Feedback.ValidationError :=
    { message, targets := .locations [.field "partner"] [] }
  check "StoreRejectsAgainstServerRecords"
    ((← submitPartner "alpine") == some [onPartner "Account is blocked."] &&
      (← submitPartner "unknown") == some [onPartner "Choose a listed business partner."] &&
      (← submitPartner "barcelona") == none)

end Tests.ServerForm
