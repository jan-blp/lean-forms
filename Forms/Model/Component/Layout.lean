module

public import Forms.Model.Member

@[expose] public section
namespace Forms.Model

inductive ControlShape where
  | text
  | choice
  deriving DecidableEq, Repr

/-- What an owned view is: a view with `holes`, or a single control of a known shape. -/
inductive ViewShape where
  | holes (count : Nat)
  | control (shape : ControlShape)
  deriving DecidableEq, Repr

/-- The shape of each owned view, innermost first. -/
abbrev ViewContext := List ViewShape

/-- A component owned by an enclosing `own`, counted from the innermost; `holes` is its hole count. -/
abbrev ViewRef (Δ : ViewContext) (holes : Nat) := Member (ViewShape.holes holes) Δ

/-- A control owned by an enclosing `ownText` or `ownChoice`. -/
abbrev ControlRef (Δ : ViewContext) (shape : ControlShape) := Member (ViewShape.control shape) Δ

namespace ViewRef
export Member (here there)
end ViewRef

/-- How a group draws its children; it does not change what they mean. -/
inductive GroupHint where
  | plain
  /-- A section of the page under a heading. -/
  | titled
  | columns
  deriving DecidableEq, Repr

inductive ChoiceHint where
  | plain
  | tabs
  deriving DecidableEq, Repr

mutual
/-- Arranges the presentations in scope without owning or evaluating them. -/
inductive Layout (Δ : ViewContext) where
  | fill {holes : Nat} (view : ViewRef Δ holes) (contents : Fills Δ holes)
  | control {shape : ControlShape} (view : ControlRef Δ shape)
  /-- A search box and the choice it narrows, drawn as one control; `picked` is shown while it is
  closed and `note` under the matches. -/
  | combobox (search : ControlRef Δ .text) (choice : ControlRef Δ .choice) (picked : Option String)
      (note : List (Layout Δ))
  | group (label : Option String) (hint : GroupHint) (children : List (Layout Δ))

inductive Fills (Δ : ViewContext) : (holes : Nat) → Type where
  | nil : Fills Δ 0
  | cons {holes : Nat}
      (content : List (Layout Δ))
      (rest : Fills Δ holes)
      : Fills Δ (holes + 1)
end

/-- Places a view without holes. -/
abbrev Layout.place
  {Δ : ViewContext}
  (view : ViewRef Δ 0)
  : Layout Δ :=
  .fill view .nil

mutual
def Layout.rename
  {Δ Δ' : ViewContext}
  (rename : {shape : ViewShape} → Member shape Δ → Member shape Δ')
  : Layout Δ → Layout Δ'
  | .fill view contents => .fill (rename view) (Fills.rename rename contents)
  | .control view => .control (rename view)
  | .combobox search choice picked note =>
    .combobox (rename search) (rename choice) picked (Layout.renameAll rename note)
  | .group label hint children => .group label hint (Layout.renameAll rename children)

def Layout.renameAll
  {Δ Δ' : ViewContext}
  (rename : {shape : ViewShape} → Member shape Δ → Member shape Δ')
  : List (Layout Δ) → List (Layout Δ')
  | [] => []
  | child :: rest => Layout.rename rename child :: Layout.renameAll rename rest

def Fills.rename
  {Δ Δ' : ViewContext}
  {holes : Nat}
  (rename : {shape : ViewShape} → Member shape Δ → Member shape Δ')
  : Fills Δ holes → Fills Δ' holes
  | .nil => .nil
  | .cons content rest => .cons (Layout.renameAll rename content) (Fills.rename rename rest)
end

end Forms.Model
