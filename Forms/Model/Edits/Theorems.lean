module

public import Forms.Model.Edits
public import Forms.Model.Collection.Theorems

public section
namespace Forms.Model.Edits

theorem apply_of
    {α Step Conflict : Type}
    (step : Step → α → Except Conflict α)
    (single : Step) :
    (free step).apply (FreeMonoid.of single) = step single :=
  funext fun value => bind_pure (step single value)

theorem replace_chain
    {α : Type}
    [DecidableEq α]
    (first second : Replace α)
    (chained : first.new = second.old)
    (value : α) :
    (replace α).apply (FreeMonoid.of first * FreeMonoid.of second) value =
      (replace α).apply (FreeMonoid.of { old := first.old, new := second.new }) value := by
  unfold replace free
  by_cases current : value = first.old <;> simp [Replace.apply, current, chained, bind, Except.bind]

section Collection

variable {β : Type} [Edits β] [DecidableEq β]

theorem modify_mul_modify
    (id : Uuid)
    (first second : Edit β)
    (collection : Collection β) :
    Edits.apply (FreeMonoid.of (.modify id first) * FreeMonoid.of (.modify id second)) collection =
      Edits.apply (FreeMonoid.of (.modify id (first * second))) collection := by
  rw [Edits.apply_mul, apply_of, apply_of, apply_of]
  cases found : collection.find? id with
  | none => simp [CollectionStep.apply, found, bind, Except.bind]
  | some item =>
    simp only [CollectionStep.apply, found, Edits.apply_mul]
    cases Edits.apply first item.value with
    | error => rfl
    | ok value =>
      simp only [bind, Except.bind, Except.map, Except.mapError, CollectionStep.apply,
        Collection.find?_setValue value found]
      cases Edits.apply second value <;> simp [Collection.setValue_setValue]

theorem modify_mul_delete
    (id : Uuid)
    (change : Edit β)
    (collection : Collection β)
    (item : Item β)
    (value : β)
    (found : collection.find? id = some item)
    (changed : Edits.apply change item.value = .ok value) :
    Edits.apply (FreeMonoid.of (.modify id change) * FreeMonoid.of (.delete { id, value }))
      collection =
      Edits.apply (FreeMonoid.of (.delete { id, value := item.value })) collection := by
  rw [Edits.apply_mul, apply_of, apply_of, apply_of]
  simp [CollectionStep.apply, found, changed, Except.map, Except.mapError, bind, Except.bind,
    Collection.find?_setValue value found, Collection.erase_setValue]

theorem insert_mul_delete
    (item : Item β)
    (collection : Collection β)
    (fresh : item.id ∉ collection.ids) :
    Edits.apply (FreeMonoid.of (.insert item) * FreeMonoid.of (.delete item)) collection =
      .ok collection := by
  rw [Edits.apply_mul, apply_of, apply_of]
  simp [CollectionStep.apply, fresh, bind, Except.bind, Collection.find?_append,
    Collection.erase_append]

end Collection

end Forms.Model.Edits
