module

public import Forms.Runtime.FormDefinition

@[expose] public section
namespace Forms.Runtime
open Lean

def Feedback.ServerError.reject
  {α : Type}
  {submitted : α}
  (first : Model.Error submitted)
  (rest : List (Model.Error submitted))
  : Feedback.ServerError :=
  .validation (.ofError first) (rest.map Feedback.ValidationError.ofError)

structure ServerForm where
  form : RegisteredForm
  State : Type
  init : IO State
  store : State → form.definition.Raw → ExceptT Feedback.ServerError IO form.definition.Raw

def ServerForm.plain (form : RegisteredForm) : ServerForm :=
  { form, State := Unit, init := pure (), store := fun () => pure }

def decodeSubmission
  (α : Type)
  [FromJson α]
  (name fingerprint : String)
  (json : Json)
  : Except String α := do
  unless (json.getObjValAs? String "fingerprint").toOption == some fingerprint do
    throw "This form is out of date. Reload the page."
  let submission ← fromJson? (α := Submission α) json
  unless submission.form == name do throw "Wrong form."
  pure submission.value

def ServerForm.submit
  (server : ServerForm)
  (state : server.State)
  (name fingerprint : String)
  (submission : Json)
  : ExceptT Feedback.ServerError IO Json :=
  letI := server.form.definition.encode
  letI := server.form.definition.decode
  do
    let value ← MonadExcept.ofExcept <|
      (decodeSubmission server.form.definition.Raw name fingerprint submission).mapError
        Feedback.ServerError.invalidRequest
    MonadExcept.ofExcept (server.form.definition.validate value)
    return toJson ({ value := ← server.store state value } : Saved server.form.definition.Raw)

end Forms.Runtime
