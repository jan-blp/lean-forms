module

public import Forms.Model.UriEscaped
public import Mathlib.Data.FinEnum

@[expose] public section
namespace Forms.Model

/-- Inverse of `ToUriEscaped`. -/
class FromUriEscaped (α : Type) where
  fromUriEscaped? : UriEscaped → Option α

export FromUriEscaped (fromUriEscaped?)

instance {α : Type} [FinEnum α] [ToUriEscaped α] : FromUriEscaped α where
  fromUriEscaped? segment := (FinEnum.toList α).find? (toUriEscaped · == segment)

instance : FromUriEscaped Nat where
  fromUriEscaped? segment := do
    let n ← segment.value.toNat?
    guard (toUriEscaped n == segment)
    return n

def Uri.hexValue? (char : Char) : Option Nat :=
  if char.isDigit then some (char.toNat - '0'.toNat)
  else if 'A' ≤ char ∧ char ≤ 'F' then some (char.toNat - 'A'.toNat + 10)
  else if 'a' ≤ char ∧ char ≤ 'f' then some (char.toNat - 'a'.toNat + 10)
  else none

/-- The UTF-8 bytes of an escaped component; each `%HH` is one byte. -/
def Uri.decodeBytes : List Char → Option (List UInt8)
  | [] => some []
  | '%' :: high :: low :: rest => do
    let high ← Uri.hexValue? high
    let low ← Uri.hexValue? low
    return (high * 16 + low).toUInt8 :: (← Uri.decodeBytes rest)
  | char :: rest => return char.toNat.toUInt8 :: (← Uri.decodeBytes rest)

/-- Inverse of `ToUriEscaped String`; `none` when the bytes are not UTF-8. -/
instance : FromUriEscaped String where
  fromUriEscaped? segment := do
    let bytes ← Uri.decodeBytes segment.value.toList
    String.fromUTF8? ⟨bytes.toArray⟩

instance : FromUriEscaped Uuid where
  fromUriEscaped? segment :=
    if canonical : Uuid.isCanonical segment.value then some ⟨segment.value, canonical⟩ else none

inductive UriPathParameter : Type 1 where
  | id
  | nat
  | enum (α : Type) [finEnum : FinEnum α] [escaped : ToUriEscaped α]

@[reducible] def UriPathParameter.Value : UriPathParameter → Type
  | .id => Uuid
  | .nat => Nat
  | .enum (α := α) (finEnum := _) (escaped := _) => α

def UriPathParameter.render : (parameter : UriPathParameter) → parameter.Value → UriEscaped
  | .id => fun uuid : Uuid => toUriEscaped uuid
  | .nat => fun n : Nat => toUriEscaped n
  | .enum (α := α) (finEnum := _) (escaped := escaped) => fun value : α => escaped.toUriEscaped value

def UriPathParameter.parse? : (parameter : UriPathParameter) → UriEscaped → Option parameter.Value
  | .id => fun segment => (fromUriEscaped? segment : Option Uuid)
  | .nat => fun segment => (fromUriEscaped? segment : Option Nat)
  | .enum (α := α) (finEnum := _) (escaped := _) => fun segment =>
    (FinEnum.toList α).find? (toUriEscaped · == segment)

/-- Types allowed as endpoint path parameters: those isomorphic to the values of some
`UriPathParameter`, so free text is not. -/
class UriPathValue (α : Type) where
  parameter : UriPathParameter
  equiv : parameter.Value ≃ α

def toUriPathSegment {α : Type} [path : UriPathValue α] (value : α) : UriEscaped :=
  path.parameter.render (path.equiv.symm value)

def fromUriPathSegment? {α : Type} [path : UriPathValue α] (segment : UriEscaped) : Option α :=
  (path.parameter.parse? segment).map path.equiv

instance : UriPathValue Uuid where
  parameter := .id
  equiv := Equiv.refl Uuid

instance : UriPathValue Nat where
  parameter := .nat
  equiv := Equiv.refl Nat

instance {α : Type} [FinEnum α] [ToUriEscaped α] : UriPathValue α where
  parameter := .enum α
  equiv := Equiv.refl α

inductive UriPathSegment : Type 1 where
  | static (segment : UriEscaped)
  | parameter (parameter : UriPathParameter)

inductive UriQuerySegment : Type 1 where
  | static (key : UriEscaped) (value : UriEscaped)
  | parameter (key : UriEscaped) (parameter : UriPathParameter)
  /-- Repeats `key` once per value. -/
  | list (key : UriEscaped) (parameter : UriPathParameter)

/-- Declare paths with `abbrev` so that `UriPath.Function` unfolds at use sites. -/
structure UriPath : Type 1 where
  segments : List UriPathSegment
  query : List UriQuerySegment

/-- `UriEscapedPath`, preceded by one argument per query parameter, in order. -/
@[reducible] def UriQuerySegment.Function : List UriQuerySegment → Type
  | [] => UriEscapedPath
  | .static _ _ :: rest => UriQuerySegment.Function rest
  | .parameter _ kind :: rest => kind.Value → UriQuerySegment.Function rest
  | .list _ kind :: rest => List kind.Value → UriQuerySegment.Function rest

/-- `UriQuerySegment.Function query`, preceded by one argument per path parameter, in order. -/
@[reducible] def UriPathSegment.Function (query : List UriQuerySegment) : List UriPathSegment → Type
  | [] => UriQuerySegment.Function query
  | .static _ :: rest => UriPathSegment.Function query rest
  | .parameter kind :: rest => kind.Value → UriPathSegment.Function query rest

@[reducible] def UriPath.Function (path : UriPath) : Type :=
  UriPathSegment.Function path.query path.segments

def UriQuerySegment.renderFrom
  (segments : List UriEscaped)
  (rendered : List UriQueryParameter)
  : (query : List UriQuerySegment) → UriQuerySegment.Function query
  | [] => { segments, query := rendered }
  | .static key value :: rest => renderFrom segments (rendered ++ [{ key, value }]) rest
  | .parameter key kind :: rest => fun value =>
    renderFrom segments (rendered ++ [{ key, value := kind.render value }]) rest
  | .list key kind :: rest => fun values =>
    renderFrom segments (rendered ++ values.map fun value => { key, value := kind.render value }) rest

def UriPathSegment.renderFrom
  (rendered : List UriEscaped)
  (query : List UriQuerySegment)
  : (segments : List UriPathSegment) → UriPathSegment.Function query segments
  | [] => UriQuerySegment.renderFrom rendered [] query
  | .static segment :: rest => renderFrom (rendered ++ [segment]) query rest
  | .parameter kind :: rest => fun value =>
    renderFrom (rendered ++ [kind.render value]) query rest

def UriPath.render (path : UriPath) : path.Function :=
  UriPathSegment.renderFrom [] path.query path.segments

end Forms.Model
