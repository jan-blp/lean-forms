module

public import Forms.Model.Lookup
public import Std.Data.String.ToNat

@[expose] public section
namespace Forms.Model

structure SelectOption (Key α : Type) where
  key : Key
  label : String
  start : α

structure SelectOptions (Key α : Type) where
  options : List (SelectOption Key α)
  keys_nodup : options.map SelectOption.key |>.Nodup := by simp <;> decide
  labels_nodup : options.map SelectOption.label |>.Nodup := by simp <;> decide

instance {n : Nat} : Key (Fin n) where
  encode index := Nat.repr index.val
  decode text :=
    text.toNat?.bind fun index => if valid : index < n then some ⟨index, valid⟩ else none
  decode_encode index := by simp [index.isLt]
  encode_ne_empty _ := Nat.repr_ne_empty

def SelectOptions.tab
  {n : Nat}
  (label : Fin n → String)
  (index : Fin n)
  : SelectOption (Fin n) (Fin n) :=
  { key := index, label := label index, start := index }

def SelectOptions.tabsLabeled
  {n : Nat}
  (label : Fin n → String)
  (labels_nodup : ((List.finRange n).map (tab label) |>.map SelectOption.label).Nodup)
  : SelectOptions (Fin n) (Fin n) where
  options := (List.finRange n).map (tab label)
  keys_nodup := by simpa [tab, Function.comp_def] using List.nodup_finRange n
  labels_nodup

/-- Suffixes each repeated label with its count so far: `a, a, b` becomes `a (1), a (2), b`. -/
def SelectOptions.countRepeats
  {n : Nat}
  (labels : Vector String n)
  (index : Fin n)
  : String :=
  let label := labels[index]
  if labels.toList.count label > 1 then
    s!"{label} ({(labels.toList.take index.val).count label + 1})"
  else
    label

/-- Counts repeated labels, or numbers the tabs when the counted labels still clash. -/
def SelectOptions.tabs
  {n : Nat}
  (labels : Vector String n)
  : SelectOptions (Fin n) (Fin n) :=
  if given : ((List.finRange n).map (tab (labels[·])) |>.map SelectOption.label).Nodup then
    tabsLabeled (labels[·]) given
  else if counted :
      ((List.finRange n).map (tab (countRepeats labels)) |>.map SelectOption.label).Nodup then
    tabsLabeled (countRepeats labels) counted
  else
    tabsLabeled (fun index => Nat.repr (index.val + 1)) (by
      simpa [tab, Function.comp_def] using
        (List.nodup_finRange n).map (f := fun index : Fin n => Nat.repr (index.val + 1))
          fun first second same => Fin.ext (by simpa using same))

theorem SelectOptions.tabs_keys
  {n : Nat}
  (labels : Vector String n)
  : (SelectOptions.tabs labels).options.map SelectOption.key = List.finRange n := by
  unfold SelectOptions.tabs
  split
  · simp [tabsLabeled, tab, Function.comp_def]
  · split <;> simp [tabsLabeled, tab, Function.comp_def]

inductive SelectOptionError where
  | unlisted
  | disabled (reason : String)
  deriving DecidableEq, Repr

def SelectOptions.choose
  {Key α : Type}
  [DecidableEq Key]
  (options : SelectOptions Key α)
  (availability : SelectOption Key α → OptionAvailability)
  (key : Key)
  : Except SelectOptionError (SelectOption Key α) :=
  match options.options.find? (fun option => decide (option.key = key)) with
  | none => .error .unlisted
  | some option => match availability option with
    | .enabled => .ok option
    | .disabled reason => .error (.disabled reason)

/-- A select lists every option, so the chosen one is checked by its own availability. -/
def SelectOptions.check
  {Key α : Type}
  [DecidableEq Key]
  (options : SelectOptions Key α)
  (availability : SelectOption Key α → OptionAvailability)
  (key : Key)
  : SelectionCheck :=
  match options.options.find? (fun option => decide (option.key = key)) with
  | none => .settled .enabled
  | some option => .settled (availability option)

end Forms.Model
