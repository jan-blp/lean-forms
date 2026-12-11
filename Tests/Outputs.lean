module

public import Forms.ExampleForms.Outputs
public import Forms.Runtime.ModelForm
public import Tests.FreshId
public import Tests.Fetch

public section
namespace Tests.Outputs
open Forms.Model Forms.Runtime Forms.ExampleForms.Outputs

private abbrev countPath : UriPath := uriPath!"/count/{Nat}"

private def check (message : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {message}")
  IO.println s!"PASS {message}"

example : True := by
  let output : InputRef [⟨.readOnly, Nat⟩] Nat := .here
  fail_if_success have bad : Action [⟨.readOnly, Nat⟩] Nat := .set output (.const 5)
  fail_if_success have owner : Var [⟨.readOnly, Nat⟩] Nat := .there .here
  trivial

private def start
  {model β : Type}
  [FormModel model]
  [Validation model]
  [Reports model]
  (component : Component [] (Raw model) β)
  (value : Raw model)
  : ModelForm.State component :=
  ModelForm.load component (ModelForm.openState (model := model) (supply := supply) component value Env.nil)

private def key
  {α β : Type}
  {component : Component [] α β}
  (state : ModelForm.State component)
  (label : String)
  (nth : Nat := 0)
  : IO ControlKey := do
  let controls := state.evaluation.view.controls
  let some control := (controls.filter (·.label == label))[nth]?
    | throw (IO.userError s!"FAIL missing {label} {nth}")
  return control.key

private def press
  {model β : Type}
  [FormModel model]
  [Validation model]
  [Reports model]
  [Lean.ToJson (Raw model)]
  {component : Component [] (Raw model) β}
  (state : ModelForm.State component)
  (label : String)
  (nth : Nat := 0)
  : IO (ModelForm.State component) := do
  IO.ofExcept (ModelForm.execute (model := model) component state (.apply (← key state label nth) none))

mutual
private def outputs (label : String) : Display.View → List String
  | .computed name value => if name == label then [value] else []
  | .stack (children := children) .. => outputsAll label children
  | .list (children := children) .. => outputsAll label children
  | .table (rows := rows) (footer := footer) .. => outputsRows label rows ++ outputs label footer
  | .keyed _ body => outputs label body
  | .combobox (note := note) .. => outputsAll label note
  | .control _ => []
  | .marker _ => []
  | .hidden => []

private def outputsAll (label : String) : List Display.View → List String
  | [] => []
  | view :: rest => outputs label view ++ outputsAll label rest

private def outputsRows (label : String) : List Display.TableRow → List String
  | [] => []
  | { cells, .. } :: rest => outputsAll label cells ++ outputsRows label rest
end

private def texts
  {α β : Type}
  {component : Component [] α β}
  (state : ModelForm.State component)
  (label : String)
  : List String :=
  outputs label state.evaluation.view

private def functions : Component [] Nat :=
  .observe
    (Component.bind (fun n : Nat => n)
      (.withOutput (.button "Use successor" (.set .here (.const (fun n : Nat => n + 1))))
        { inputs := inputs[.ui (Ref.here)], run := id }))
    (.computed "Result" {
      inputs := inputs[.ui (Ref.here : InputRef _ (Nat → Nat))]
      run := fun f => toString (f 41) })

private def modelDependent : Component [] Nat :=
  .observe
    (Component.bind (0 : Nat)
      (.withOutput (.button "Increment" (.set .here { inputs := inputs[.ui (Ref.here)], run := fun n => n + 1 }))
        { inputs := inputs[.ui (Ref.here), path[]], run := fun count value => count + value }))
    (.group "Consumers" [
      .field .self "Model" .natural,
      .computed "Observed" { inputs := inputs[.ui (Ref.here : InputRef _ Nat)], run := toString }])

def run : IO Unit := do
  let opened := start (model := Nat) single 10
  check "ProducerOutputStartsFromOwnedState" (texts opened "Observer one" == ["0"])
  let incremented ← press (model := Nat) opened "Increment"
  check "IndependentObserversReadOwnedOutput"
    (texts incremented "Observer one" == ["1"] && texts incremented "Observer two" == ["Twice: 2"] && incremented.value == 10)
  let privateChanged ← press (model := Nat) incremented "Change private"
  check "PrivateProducerStateIsNotPartOfOutput"
    (texts privateChanged "Observer one" == ["1"] && texts privateChanged "Private value" == ["101"])
  let remembered ← press (model := Nat) privateChanged "Remember output"
  let latest ← press (model := Nat) remembered "Increment"
  check "OutputIsObservedWithoutAStoredCopy"
    (texts latest "Observer one" == ["2"] && texts latest "Remembered" == ["1"])
  let rememberedAgain ← press (model := Nat) latest "Remember output"
  check "ConsumerActionsReadCurrentOutput" (texts rememberedAgain "Remembered" == ["2"])
  let independent := Component.group "Independent instances" [single.void, single.void]
  let independentUpdated ← press (model := Nat) (start (model := Nat) independent 10) "Increment"
  check "OutputReferencesBelongToTheirInstance" (texts independentUpdated "Observer one" == ["1", "0"])
  let reset ← IO.ofExcept (ModelForm.execute (model := Nat) single rememberedAgain .reset)
  check "OutputResetRestoresBothSubtrees"
    (texts reset "Observer one" == ["0"] && texts reset "Private value" == ["100"] && texts reset "Remembered" == ["0"])
  let pending := { latest with ui := { latest.ui with pending := true } }
  let rejected ← IO.ofExcept (ModelForm.execute (model := Nat) single pending (.apply (← key pending "Increment") none))
  check "OutputOwnerRespectsPendingState"
    (texts rejected "Observer one" == ["2"] && rejected.ui.rejection == some "Submission is in progress.")

  let functionUpdated ← press (model := Nat) (start (model := Nat) functions 0) "Use successor"
  check "OutputsNeedNoSerialization" (texts functionUpdated "Result" == ["42"])
  let dependent := start (model := Nat) modelDependent 10
  let changedModel ← IO.ofExcept (ModelForm.execute (model := Nat) modelDependent dependent
    (.apply (← key dependent "Model") (some (.text "17"))))
  let changedOwner ← press (model := Nat) changedModel "Increment"
  check "OutputObservesConsumerModelEditsAndOwnerStateTogether"
    (changedOwner.value == 17 && texts changedOwner "Observed" == ["18"])

  let pairs := start (model := Collection Nat) nested initial
  let left ← press (model := Collection Nat) pairs "Increment"
  let both ← press (model := Collection Nat) left "Increment" 1
  let other ← press (model := Collection Nat) both "Increment" 3
  let otherTwice ← press (model := Collection Nat) other "Increment" 3
  check "CompositeConsumesChildOutputsAndExportsSum"
    (texts otherTwice "Pair sum" == ["2", "2"] && texts otherTwice "Pair totals" == ["2, 2"] &&
      texts otherTwice "Overall sum" == ["4"])
  let survivor ← press (model := Collection Nat) otherTwice "Remove"
  check "RepeatedCompositeRetainsNestedStateAfterRemoval"
    (texts survivor "Pair sum" == ["2"] && texts survivor "Overall sum" == ["2"] && survivor.value.values == [20])
  let added ← press (model := Collection Nat) survivor "Add pair"
  check "NewRowStartsWithItsOwnOutput" (texts added "Pair totals" == ["2, 0"])
  let empty ← press (model := Collection Nat) (← press (model := Collection Nat) added "Remove") "Remove"
  check "NoRowsMeansNoCollectedOutputs" (texts empty "Pair totals" == [""] && texts empty "Overall sum" == ["0"])
  let resetRows ← IO.ofExcept (ModelForm.execute (model := Collection Nat) nested otherTwice .reset)
  check "ResetRestoresCollectedOutputs" (texts resetRows "Pair totals" == ["0, 0"] && resetRows.value == initial)

  let loaded : Component [] Nat := .load (.const (.pure true)) fun
    | .ready true => single.void
    | _ => .computed "Status" (.const "Loading")
  let embedded := Component.group "Normal nesting" [
    loaded,
    (Component.zoom? (.const (some .self)) single).void]
  let embeddedUpdated ← press (model := Nat) (start (model := Nat) embedded 10) "Increment" 1
  check "ObservationsEmbedUnderLoadAndZoom" (texts embeddedUpdated "Observer one" == ["0", "1"])
  let disabled := Component.disabledWhen (.const true) single
  let disabledOpened := start (model := Nat) disabled 10
  let disabledResult ← press (model := Nat) disabledOpened "Increment"
  check "ObservationUsesNormalAvailabilityChecks"
    (disabledResult.ui.rejection == some (toString InvocationError.disabled) && texts disabledResult "Observer one" == ["0"])

  let table : Component [] (Collection Nat) := Component.void <| .table .self "Rows"
      (.numbered "Row") "Add row" 0 columns[
    "Counters" => .observe pair
      (.computed "Cell total" { inputs := inputs[.ui (Ref.here : InputRef _ Nat)], run := toString })]
  let tableChanged ← press (model := Collection Nat)
    (start (model := Collection Nat) table initial) "Increment" 1
  check "NestedOutputsWorkInsideTableCells" (texts tableChanged "Cell total" == ["1", "0"])

  let remote : Component [] Nat := .observe counter
    (.loadWith {
      inputs := inputs[.ui (Ref.here : InputRef _ Nat)]
      run := fun count => .fetch { method := .get, url := countPath.render count, body := none } (Lean.fromJson? (α := Nat)) }
      (fun value => .computed "Loaded output" (.const (toString value))))
  let remoteOpened := start (model := Nat) remote 10
  check "ConsumerRequestsReadInitialOutput"
    (remoteOpened.outbox == [.fetch {
      request := { method := .get, url := countPath.render 0, body := none }, generation := 0 }])
  let remoteChanged ← press (model := Nat) remoteOpened "Increment"
  check "ConsumerRequestsReadUpdatedOutput"
    (remoteChanged.outbox == [.fetch {
      request := { method := .get, url := countPath.render 1, body := none }, generation := 1 }])
  let remoteLoaded ← IO.ofExcept (ModelForm.execute (model := Nat) remote remoteChanged
    (.loaded (← pendingFetch remoteChanged { method := .get, url := countPath.render 1, body := none })
      (.ok (Lean.toJson (13 : Nat)))))
  check "ObservedConsumersUseNormalLoadLifecycle" (texts remoteLoaded "Loaded output" == ["13"])

  let outer : Component [] Nat := .bind (0 : Nat) <|
    let count : Var [⟨.writable, Nat⟩] Nat := .here
    let observation : Computation [⟨.writable, Nat⟩] Nat Nat := {
      inputs := inputs[.ui count], run := id }
    .observe (Component.withOutput (.computed "Outer count" (toString <$> observation)) observation)
      (.group "Consumer" [
        .button "Set outer" (.set count.there (.const 5)),
        .computed "Outer observed" { inputs := inputs[.ui (Ref.here : InputRef _ Nat)], run := toString }])
  let outerUpdated ← press (model := Nat) (start (model := Nat) outer 0) "Set outer"
  check "ConsumerUpdatesPreserveSurroundingContext"
    (texts outerUpdated "Outer count" == ["5"] && texts outerUpdated "Outer observed" == ["5"])

end Tests.Outputs
