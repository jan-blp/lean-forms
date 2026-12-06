module

public import Forms.Model.Collection
public import Mathlib.Algebra.Group.Defs

@[expose] public section
namespace Forms.Model

class Edits (α : Type) where
  Step : Type
  Conflict : Type
  apply : Step → α → Except Conflict α

attribute [reducible] Edits.Step Edits.Conflict

namespace Edits

structure Edit (α : Type) [Edits α] where
  steps : List (Step α)

namespace Edit

variable {α : Type} [Edits α]

def of (step : Step α) : Edit α where
  steps := [step]

instance : Monoid (Edit α) where
  one := { steps := [] }
  mul first second := { steps := first.steps ++ second.steps }
  mul_assoc first second third :=
    congrArg Edit.mk (List.append_assoc first.steps second.steps third.steps)
  one_mul _ := rfl
  mul_one edit := congrArg Edit.mk (List.append_nil edit.steps)

def apply (edit : Edit α) (value : α) : Except (Conflict α) α :=
  edit.steps.foldlM (fun value step => Edits.apply step value) value

end Edit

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
def replace (α : Type) [DecidableEq α] : Edits α where
  Step := Replace α
  Conflict := Mismatch α
  apply := Replace.apply

@[reducible] instance : Edits String := replace String
@[reducible] instance : Edits Bool := replace Bool
@[reducible] instance : Edits Nat := replace Nat
@[reducible] instance : Edits Int := replace Int
@[reducible] instance : Edits Int32 := replace Int32
@[reducible] instance : Edits Int64 := replace Int64
@[reducible] instance : Edits Decimal := replace Decimal
@[reducible] instance : Edits Std.Time.PlainDate := replace Std.Time.PlainDate
@[reducible] instance : Edits Uuid := replace Uuid
@[reducible] instance {α : Type} [DecidableEq α] : Edits (List α) := replace (List α)
@[reducible] instance {α : Type} {p : α → Prop} [DecidableEq α] : Edits (Subtype p) :=
  replace (Subtype p)

-- TODO: `clear` and `CollectionStep.delete` carry the whole old value; send a hash on the wire
inductive OptionStep (α : Type) [Edits α] where
  | fill (value : α)
  | clear (old : α)
  | edit (step : Step α)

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
  | .edit step, some value => (Edits.apply step value).map some |>.mapError .inner
  | .edit _, none => .error .absent

@[reducible] instance {α : Type} [Edits α] [DecidableEq α] : Edits (Option α) where
  Step := OptionStep α
  Conflict := OptionConflict α (Conflict α)
  apply := OptionStep.apply

inductive CollectionStep (β : Type) [Edits β] where
  | insert (item : Item β)
  | delete (item : Item β)
  | modify (id : Uuid) (step : Step β)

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
  | .modify id step, collection =>
    match collection.find? id with
    | none => .error (.missing id)
    | some item =>
      (Edits.apply step item.value).map (collection.setValue id) |>.mapError (.item id)

@[reducible] instance {β : Type} [Edits β] [DecidableEq β] : Edits (Collection β) where
  Step := CollectionStep β
  Conflict := CollectionConflict β (Conflict β)
  apply := CollectionStep.apply

end Edits

end Forms.Model
