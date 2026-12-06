module

public import Forms.Model.Collection
public import Mathlib.Algebra.FreeMonoid.Basic

@[expose] public section
namespace Forms.Model

class Edits (α : Type) where
  Edit : Type
  Conflict : Type
  [monoid : Monoid Edit]
  apply : Edit → α → Except Conflict α
  apply_one : ∀ x, apply 1 x = .ok x
  apply_mul : ∀ e f x, apply (e * f) x = apply e x >>= apply f

attribute [reducible] Edits.Edit Edits.Conflict
attribute [instance_reducible] Edits.monoid
attribute [instance] Edits.monoid

namespace Edits

@[reducible]
def free
    {α Step Conflict : Type}
    (step : Step → α → Except Conflict α) :
    Edits α where
  Edit := FreeMonoid Step
  Conflict := Conflict
  apply edit x := edit.toList.foldlM (fun x s => step s x) x
  apply_one _ := rfl
  apply_mul e f x := by
    simp only [FreeMonoid.toList_mul, List.foldlM_append]

structure Replace (α : Type) where
  old : α
  new : α
  deriving DecidableEq, Repr

structure Mismatch (α : Type) where
  expected : α
  found : α
  deriving DecidableEq, Repr

def Replace.apply
    {α : Type}
    [DecidableEq α]
    (step : Replace α)
    (value : α) :
    Except (Mismatch α) α :=
  if value = step.old then .ok step.new else .error { expected := step.old, found := value }

@[reducible]
def replace (α : Type) [DecidableEq α] : Edits α :=
  free (Replace.apply (α := α))

@[reducible] instance : Edits String := replace String
@[reducible] instance : Edits Bool := replace Bool
@[reducible] instance : Edits Nat := replace Nat
@[reducible] instance : Edits Int := replace Int
@[reducible] instance : Edits Int32 := replace Int32
@[reducible] instance : Edits Int64 := replace Int64
@[reducible] instance : Edits Decimal := replace Decimal
@[reducible] instance : Edits Std.Time.PlainDate := replace Std.Time.PlainDate
@[reducible] instance : Edits Uuid := replace Uuid

-- TODO: `clear` and `CollectionStep.delete` carry the whole old value; send a hash on the wire
inductive OptionStep (α : Type) [Edits α] where
  | fill (value : α)
  | clear (old : α)
  | edit (change : Edit α)

inductive OptionConflict (α ε : Type) where
  | present
  | absent
  | mismatch (mismatch : Mismatch α)
  | inner (conflict : ε)
  deriving DecidableEq, Repr

def OptionStep.apply
    {α : Type}
    [Edits α]
    [DecidableEq α] :
    OptionStep α → Option α → Except (OptionConflict α (Conflict α)) (Option α)
  | .fill value, none => .ok (some value)
  | .fill _, some _ => .error .present
  | .clear old, some value =>
    if value = old then .ok none else .error (.mismatch { expected := old, found := value })
  | .clear _, none => .error .absent
  | .edit change, some value => (Edits.apply change value).map some |>.mapError .inner
  | .edit _, none => .error .absent

@[reducible] instance {α : Type} [Edits α] [DecidableEq α] : Edits (Option α) :=
  free (OptionStep.apply (α := α))

inductive CollectionStep (β : Type) [Edits β] where
  | insert (item : Item β)
  | delete (item : Item β)
  | modify (id : Uuid) (change : Edit β)

inductive CollectionConflict (β ε : Type) where
  | duplicate (id : Uuid)
  | missing (id : Uuid)
  | mismatch (id : Uuid) (mismatch : Mismatch β)
  | item (id : Uuid) (conflict : ε)
  deriving DecidableEq, Repr

def CollectionStep.apply
    {β : Type}
    [Edits β]
    [DecidableEq β] :
    CollectionStep β → Collection β → Except (CollectionConflict β (Conflict β)) (Collection β)
  | .insert item, collection =>
    if used : item.id ∈ collection.ids then .error (.duplicate item.id)
    else .ok (collection.append item.id item.value used)
  | .delete item, collection =>
    match collection.find? item.id with
    | none => .error (.missing item.id)
    | some current =>
      if current.value = item.value then .ok (collection.erase item.id)
      else .error (.mismatch item.id { expected := item.value, found := current.value })
  | .modify id change, collection =>
    match collection.find? id with
    | none => .error (.missing id)
    | some item =>
      (Edits.apply change item.value).map (collection.setValue id) |>.mapError (.item id)

@[reducible] instance {β : Type} [Edits β] [DecidableEq β] : Edits (Collection β) :=
  free (CollectionStep.apply (β := β))

end Edits

end Forms.Model
