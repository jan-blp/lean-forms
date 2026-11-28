module

public import Forms.ExampleForms.Registry
public import Tests.FreshId
public import Tests.Fetch
public import Tests.Combobox

public section
namespace Tests.SearchSelect
open Lean Forms.Model Forms.Runtime Forms.ExampleForms

private def check (message : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {message}")
  IO.println s!"PASS {message}"

private abbrev State := ModelForm.State Delivery.form

private def execute (state : State) (input : ModelForm.Event Delivery.Raw) : IO State :=
  IO.ofExcept (ModelForm.execute (model := Delivery) Delivery.form state input)

private def control? (state : State) (label : String) : Option Display.Control :=
  (ModelForm.snapshot Delivery.form state).controls.find? (·.label == label)

private def control (state : State) (label : String) : IO Display.Control := do
  let some control := control? state label | throw (IO.userError s!"FAIL no control {label}")
  return control

private def apply (state : State) (label : String) (argument : Option Input) : IO State := do
  execute state (.apply (← control state label).key argument)

private def settle (state : State) : IO State :=
  (state.outbox.filterMap fun
    | .fetch fetch => some fetch.request
    | .submit
    | .call _
    | .focus _ => none).foldlM (init := state) fun state request => do
    execute state (.loaded (← pendingFetch state request)
      ((Delivery.serve request).elim (.error "Not found.") .ok))

private def country (state : State) : IO Combobox.Found :=
  Combobox.find (ModelForm.snapshot Delivery.form state).view "Country"

private def germany : Reference Country := ⟨.germany, "Germany"⟩

private def labels (references : List (Reference String)) : List String :=
  let results := (LookupResults.ofList (references.map LookupCandidate.ofReference) false).toOption
  (results.map fun results => (SearchChoices.of results).options.options.map (·.label)).getD []

def run : IO Unit := do
  let definition := FormDefinition.ofModel Delivery Delivery.form Delivery.initial
  let (opened, _) ← IO.ofExcept (definition.openState (toJson Delivery.initial) supply)
  let opened : State ← settle opened
  check "SearchSelectListsOnOpen"
    ((← country opened).options == ["Austria", "Belgium", "Germany", "Catalonia", "France"])
  let shown ← country opened
  check "SearchSelectSearchesWhileTyping"
    (shown.search.input.commit == .whileTyping && shown.search.label == "Country")
  let chosen ← execute opened
    (.apply shown.choice.key (some (.text (Combobox.wire germany))))
  check "SearchSelectChooseStores" (chosen.value.country == some germany)
  let cleared ← apply chosen "Clear" none
  check "SearchSelectClear" (cleared.value.country.isNone && (control? cleared "Clear").isNone)
  check "SearchSelectSuffixesRepeatedLabels"
    (labels [⟨"GE", "Georgia"⟩, ⟨"US-GA", "Georgia"⟩, ⟨"ES", "Spain"⟩] ==
      ["Georgia (GE)", "Georgia (US-GA)", "Spain"])
  check "SearchSelectFallsBackToKeys"
    (labels [⟨"x", "Acme (1)"⟩, ⟨"1", "Acme"⟩, ⟨"2", "Acme"⟩] ==
      ["\"x\"", "\"1\"", "\"2\""])

end Tests.SearchSelect
