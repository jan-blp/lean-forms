module

public import Forms.ExampleForms.Registry
public import Tests.FreshId

public section
namespace Tests.Invocation
open Forms.Model Forms.Runtime Forms.ExampleForms

private def check (message : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {message}")
  IO.println s!"PASS {message}"

private def argument : Display.Editor → Option Input
  | .field (.text .natural _ _) _ => some (.text "1")
  | .field (.text _ _ _) _ => some (.text "x")
  | .field (.checkbox value) _ => some (.boolean !value)
  | .field (.choices selected _) _ => some (.texts selected)
  | .choice (selected := selected) (hint := .plain) .. => some (.text selected)
  | .choice (selected := selected) (options := options) (hint := .tabs) .. =>
    let values := options.map (·.value)
    some (.text (values.getD ((values.idxOf selected + 1) % values.length.max 1) selected))
  | .action => none
  | .hostWidget .. => none

private def keyOf
  {α : Type}
  (form : Component [] α)
  (value : α)
  (label : String)
  (nth : Nat := 0)
  : ControlKey :=
  let controls := (ModelView.render form value {} [] Env.nil).controls.filter (·.label == label)
  (controls[nth]?.map (·.key)).getD (.edit [.field "missing"])

private def perform
  {α : Type}
  (form : Component [] α)
  (value : α)
  (key : ControlKey)
  (argument : Option Input)
  : Except ModelForm.Rejection α := do
  let invocation ← ((ModelView.decodeKey form {} value key argument Env.nil).run' supply).mapError .ofAction
  return invocation.value

private def rejected
  {α : Type}
  (form : Component [] α)
  (value : α)
  (key : ControlKey)
  (argument : Option Input)
  : Option ModelForm.Rejection :=
  match perform form value key argument with
  | .ok _ => none
  | .error rejection => some rejection

private def stale (error : InvocationError) : Option ModelForm.Rejection :=
  some (.stale (.invocation error))

private def clientBug (error : ClientBug) : Option ModelForm.Rejection :=
  some (.clientBug error)

/-- Every control `render` emits decodes and applies to the value it was rendered from. -/
private def everyControlApplies {α : Type} (form : Component [] α) (value : α) : Bool :=
  (ModelView.render form value {} [] Env.nil).controls.all fun control =>
    (perform form value control.key (argument control.input)).toBool

def run : IO Unit := do
  check "InvocationPersonControls" (everyControlApplies Person.form ⟨"Ada", 20, true, ⟨"Lambda Lane"⟩⟩)
  check "InvocationOrderControls" (everyControlApplies Order.form Order.initial)
  check "InvocationExpensesControls" (everyControlApplies ExpenseReport.listForm ExpenseReport.initial)
  check "InvocationTableControls" (everyControlApplies ExpenseReport.form ExpenseReport.initial)
  let street := keyOf Person.form ⟨"Ada", 20, true, ⟨"Lambda Lane"⟩⟩ "Street"
  check "InvocationEdit"
    ((perform Person.form ⟨"Ada", 20, true, ⟨"Lambda Lane"⟩⟩ street (some (.text "Road"))).toOption.map (·.address.street)
      == some "Road")
  check "InvocationHidden"
    (rejected Person.form Person.initial street (some (.text "Road")) == stale .absent)
  let manyItems := { Order.initial with quantity := 11 }
  check "InvocationDisabled"
    (rejected Order.form manyItems (keyOf Order.form manyItems "Gift wrap") (some (.boolean true))
      == stale .disabled)
  check "InvocationMissingArgument"
    (rejected Person.form Person.initial (keyOf Person.form Person.initial "Age") none
      == clientBug .missingArgument)
  check "InvocationInvalidArgument"
    (rejected Person.form Person.initial (keyOf Person.form Person.initial "Age") (some (.text "abc"))
      == some (.input "Enter a non-negative whole number."))
  check "InvocationUnknownKey"
    (rejected Person.form Person.initial (.edit [.field "missing"]) none == stale .absent)
  check "InvocationWrongArgument"
    (rejected Person.form Person.initial (keyOf Person.form Person.initial "Age") (some (.boolean true))
      == clientBug (.wrongArgument "text"))
  let opened := ModelForm.openState (model := Person) (supply := supply) Person.form Person.initial Env.nil
  let age := keyOf Person.form Person.initial "Age"
  let initiallyInvalid := ModelForm.openState (model := Person) (supply := supply) Person.form
    { Person.initial with age := 150 } Env.nil
  let initialSnapshot := ModelForm.snapshot Person.form initiallyInvalid
  check "ValidationVisibleOnOpen"
    ((initialSnapshot.controls.find? (·.label == "Age")).map (·.errors) == some ["Age must be at most 120."] &&
      initiallyInvalid.outbox.isEmpty)
  let edited ← IO.ofExcept (ModelForm.execute (model := Person) Person.form opened (.apply age (some (.text "150"))))
  let editedSnapshot := ModelForm.snapshot Person.form edited
  check "ValidationVisibleBeforeSubmit"
    ((editedSnapshot.controls.find? (·.label == "Age")).map (·.errors) == some ["Age must be at most 120."] &&
      edited.outbox.isEmpty && !edited.ui.pending)
  let corrected ← IO.ofExcept (ModelForm.execute (model := Person) Person.form initiallyInvalid (.apply age (some (.text "21"))))
  let correctedSnapshot := ModelForm.snapshot Person.form corrected
  check "ValidationClearsBeforeSubmit"
    correctedSnapshot.errors.isEmpty
  let reset ← IO.ofExcept (ModelForm.execute (model := Person) Person.form corrected .reset)
  check "ResetKeepsInitialValidationVisible"
    (((ModelForm.snapshot Person.form reset).controls.find? (·.label == "Age")).map (·.errors)
      == some ["Age must be at most 120."])
  check "EventInputRejects"
    ((ModelForm.event (model := Person) Person.form opened (.apply age (some (.text "abc")))).toOption.bind
      (·.ui.rejection) == some "Enter a non-negative whole number.")
  check "EventStaleRejects"
    ((ModelForm.event (model := Person) Person.form opened (.apply street (some (.text "Road")))).toOption.bind
      (·.ui.rejection) == some (toString InvocationError.absent))
  check "EventProtocolFails"
    !(ModelForm.event (model := Person) Person.form opened (.apply age none)).toBool
  let shipping := keyOf Order.form Order.initial "Shipping"
  check "InvocationUnavailableBranch"
    (rejected Order.form Order.initial shipping (some (.text "drone"))
      == stale (.unavailableBranch "drone"))
  match perform Order.form Order.initial shipping (some (.text "express")) with
  | .error rejection => throw (IO.userError s!"FAIL InvocationSelect: {rejection}")
  | .ok express =>
    let phone := keyOf Order.form express "Phone"
    let edited := perform Order.form express phone (some (.text "079"))
    check "InvocationSelectedBranchEdits" edited.toBool
    check "InvocationInactiveBranch"
      (rejected Order.form Order.initial phone (some (.text "1")) == stale .absent)
    check "InvocationReselectKeeps"
      ((edited >>= fun edited => perform Order.form edited shipping (some (.text "express"))).toOption.map Lean.toJson
        == edited.toOption.map Lean.toJson)
  let add := keyOf ExpenseReport.listForm ExpenseReport.initial "Add expense"
  check "InvocationUnexpectedArgument"
    (rejected ExpenseReport.listForm ExpenseReport.initial add (some (.text "x"))
      == clientBug .unexpectedArgument)
  match perform ExpenseReport.listForm ExpenseReport.initial add none with
  | .error rejection => throw (IO.userError s!"FAIL InvocationAdd: {rejection}")
  | .ok longer =>
    check "InvocationAdd" (longer.expenses.length == ExpenseReport.initial.expenses.length + 1)
    let removeLast := keyOf ExpenseReport.listForm longer "Remove" ExpenseReport.initial.expenses.length
    check "InvocationMissingItem"
      (rejected ExpenseReport.listForm ExpenseReport.initial removeLast none == stale .absent)

end Tests.Invocation
