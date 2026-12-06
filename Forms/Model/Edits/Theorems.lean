module

public import Forms.Model.Edits
public import Forms.Model.Collection.Theorems

public section
namespace Forms.Model.Edits

section Edit

variable {α : Type} [Edits α]

@[simp] theorem Edit.steps_one : (1 : Edit α).steps = [] :=
  rfl

@[simp] theorem Edit.steps_mul (first second : Edit α) :
    (first * second).steps = first.steps ++ second.steps :=
  rfl

@[simp] theorem Edit.steps_of (step : Step α) : (Edit.of step).steps = [step] :=
  rfl

theorem Edit.apply_one (value : α) : (1 : Edit α).apply value = .ok value :=
  rfl

theorem Edit.apply_mul
    (first second : Edit α)
    (value : α) :
    (first * second).apply value = first.apply value >>= second.apply := by
  simp only [Edit.apply, Edit.steps_mul, List.foldlM_append]
  rfl

theorem Edit.apply_of (step : Step α) : (Edit.of step).apply = Edits.apply step :=
  funext fun value => bind_pure (Edits.apply step value)

end Edit

theorem replace_then_replace
    {α : Type}
    [DecidableEq α]
    (first second : Replace α)
    (chained : first.new = second.old)
    (value : α) :
    first.apply value >>= second.apply =
      Replace.apply { old := first.old, new := second.new } value := by
  by_cases current : value = first.old <;> simp [Replace.apply, current, chained, bind, Except.bind]

section Collection

variable {β : Type} [Edits β] [DecidableEq β]

theorem modify_then_modify
    (id : Uuid)
    (first second merged : Step β)
    (merges : ∀ value, Edits.apply first value >>= Edits.apply second = Edits.apply merged value)
    (collection : Collection β) :
    CollectionStep.apply (.modify id first) collection >>=
        CollectionStep.apply (.modify id second) =
      CollectionStep.apply (.modify id merged) collection := by
  cases found : collection.find? id with
  | none => simp [CollectionStep.apply, found, bind, Except.bind]
  | some item =>
    simp only [CollectionStep.apply, found, ← merges item.value]
    cases Edits.apply first item.value with
    | error => rfl
    | ok value =>
      simp only [bind, Except.bind, Except.map, Except.mapError, CollectionStep.apply,
        Collection.find?_setValue value found]
      cases Edits.apply second value <;> simp [Collection.setValue_setValue]

theorem modify_then_delete
    (id : Uuid)
    (step : Step β)
    (collection : Collection β)
    (item : Item β)
    (value : β)
    (found : collection.find? id = some item)
    (changed : Edits.apply step item.value = .ok value) :
    CollectionStep.apply (.modify id step) collection >>=
        CollectionStep.apply (.delete { id, value }) =
      CollectionStep.apply (.delete { id, value := item.value }) collection := by
  simp [CollectionStep.apply, found, changed, Except.map, Except.mapError, bind, Except.bind,
    Collection.find?_setValue value found, Collection.erase_setValue]

theorem insert_then_delete
    (item : Item β)
    (collection : Collection β)
    (fresh : item.id ∉ collection.ids) :
    CollectionStep.apply (.insert item) collection >>= CollectionStep.apply (.delete item) =
      .ok collection := by
  simp [CollectionStep.apply, fresh, bind, Except.bind, Collection.find?_append,
    Collection.erase_append]

end Collection

end Forms.Model.Edits
