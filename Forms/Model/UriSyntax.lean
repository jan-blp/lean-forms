module

public import Forms.Model.UriPath
public meta import Forms.Model.UriEscaped

public section
namespace Forms.Model
open Lean

/-- Query values, each repeating the parameter's key; `none` and `[]` leave it out. -/
class ToUriQueryValues (α : Type) where
  toUriQueryValues : α → List UriEscaped

export ToUriQueryValues (toUriQueryValues)

instance {α : Type} [ToUriEscaped α] : ToUriQueryValues α where
  toUriQueryValues value := [toUriEscaped value]

instance {α : Type} [ToUriEscaped α] : ToUriQueryValues (Option α) where
  toUriQueryValues value := value.toList.map toUriEscaped

instance {α : Type} [ToUriEscaped α] : ToUriQueryValues (List α) where
  toUriQueryValues values := values.map toUriEscaped

/-- Inverse of `ToUriQueryValues`, from the values of every parameter with the key. -/
class FromUriQueryValues (α : Type) where
  fromUriQueryValues? : List UriEscaped → Option α

export FromUriQueryValues (fromUriQueryValues?)

instance {α : Type} [FromUriEscaped α] : FromUriQueryValues α where
  fromUriQueryValues?
    | [value] => fromUriEscaped? value
    | [] => none
    | _ :: _ :: _ => none

instance {α : Type} [FromUriEscaped α] : FromUriQueryValues (Option α) where
  fromUriQueryValues?
    | [] => some none
    | [value] => (fromUriEscaped? value).map some
    | _ :: _ :: _ => none

instance {α : Type} [FromUriEscaped α] : FromUriQueryValues (List α) where
  fromUriQueryValues? values := values.mapM fromUriEscaped?

private meta inductive UriPiece where
  | char (char : Char)
  | hole (term : Term)

private meta inductive UriPartSyntax where
  | static (text : String)
  | hole (term : Term)

private meta structure UriQuerySyntax where
  key : String
  value : UriPartSyntax

private meta structure UriSyntax where
  segments : List UriPartSyntax
  query : List UriQuerySyntax

private meta def splitPieces (separator : Char) (pieces : List UriPiece) : List (List UriPiece) :=
  let (parts, current) := pieces.foldl (init := (#[], #[])) fun (parts, current) piece =>
    match piece with
    | .char char => if char = separator then (parts.push current.toList, #[]) else (parts, current.push piece)
    | .hole _ => (parts, current.push piece)
  (parts.push current.toList).toList

/-- The pieces before the first `separator`, and those after it if there is one. -/
private meta def splitFirstPiece
  (separator : Char)
  (pieces : List UriPiece)
  : List UriPiece × Option (List UriPiece) :=
  match pieces.findIdx? fun
    | .char char => char = separator
    | .hole _ => false with
  | some index => (pieces.take index, some (pieces.drop (index + 1)))
  | none => (pieces, none)

private meta def staticText
  (path : TSyntax `interpolatedStrKind)
  (pieces : List UriPiece)
  (message : String)
  : MacroM String := do
  let characters ← pieces.mapM fun
    | .char char => pure char
    | .hole term => Macro.throwErrorAt term message
  let text := String.ofList characters
  unless Uri.isEscaped characters do
    Macro.throwErrorAt path s!"{text.quote} needs escaping; interpolate it instead"
  return text

private meta def part
  (path : TSyntax `interpolatedStrKind)
  (pieces : List UriPiece)
  (message : String)
  : MacroM UriPartSyntax := do
  match pieces with
  | [.hole term] => return .hole term
  | pieces => return .static (← staticText path pieces message)

private meta def parseUri (path : TSyntax `interpolatedStrKind) : MacroM UriSyntax := do
  let mut pieces : Array UriPiece := #[]
  for element in path.raw.getArgs do
    match element.isInterpolatedStrLit? with
    | some text => pieces := pieces ++ text.toList.toArray.map .char
    | none => pieces := pieces.push (.hole ⟨element⟩)
  let (pathPieces, queryPieces) := splitFirstPiece '?' pieces.toList
  let segments ← match pathPieces with
    | [] => pure []
    | .char '/' :: rest =>
      (splitPieces '/' rest).mapM (part path · "An interpolated value must be a whole segment")
    | _ :: _ => Macro.throwErrorAt path "A URI path must start with `/`"
  let query ← match queryPieces with
    | none => pure []
    | some [] => Macro.throwErrorAt path "A `?` must be followed by query parameters"
    | some (head :: tail) => (splitPieces '&' (head :: tail)).mapM fun parameter => do
      match splitFirstPiece '=' parameter with
      | (_, none) => Macro.throwErrorAt path "A query parameter needs `key=value`"
      | (key, some value) =>
        return {
          key := ← staticText path key "A query key cannot be interpolated"
          value := ← part path value "An interpolated value must be a whole query value" }
  return { segments, query }

/-- A `UriEscapedPath`. Each `{value}` is a whole segment or query value. A segment must be a
`UriPathValue` (of type which is a case of UriPathParameter); a query value is rendered by `ToUriQueryValues`, so it may
also be free text, an `Option` or a `List`. -/
syntax:max "uri!" interpolatedStr(term) : term

/-- A `UriPath` template; each `{Type}` is a parameter: `{Uuid}`, `{Nat}` or an enum, and
`{List Type}` as a query value. -/
syntax:max "uriPath!" interpolatedStr(term) : term

private meta def parameterSyntax (type : Term) : MacroM Term :=
  match type with
  | `(Uuid) => `(UriPathParameter.id)
  | `(Nat) => `(UriPathParameter.nat)
  | _ => `(UriPathParameter.enum $type)

macro_rules
  | `(uri! $path:interpolatedStr) => do
    let uri ← parseUri path
    let segments ← uri.segments.mapM fun
      | .static text => `(({ value := $(quote text) } : UriEscaped))
      | .hole term => `(toUriPathSegment $term)
    let query ← uri.query.mapM fun parameter => do
      let key ← `(({ value := $(quote parameter.key) } : UriEscaped))
      match parameter.value with
      | .static text => `([({ key := $key, value := { value := $(quote text) } } : UriQueryParameter)])
      | .hole term => `((toUriQueryValues $term).map fun value => ({ key := $key, value } : UriQueryParameter))
    `(({ segments := [$segments.toArray,*], query := [$query.toArray,*].flatten } : UriEscapedPath))

macro_rules
  | `(uriPath! $path:interpolatedStr) => do
    let uri ← parseUri path
    let segments ← uri.segments.mapM fun
      | .static text => `(UriPathSegment.static { value := $(quote text) })
      | .hole term => do
        if let `(List $_) := term then
          Macro.throwErrorAt term "A list parameter must be a query value"
        `(UriPathSegment.parameter $(← parameterSyntax term))
    let query ← uri.query.mapM fun parameter => do
      let key ← `(({ value := $(quote parameter.key) } : UriEscaped))
      match parameter.value with
      | .static text => `(UriQuerySegment.static $key { value := $(quote text) })
      | .hole term => do
        match term with
        | `(List $type) => `(UriQuerySegment.list $key $(← parameterSyntax type))
        | _ => `(UriQuerySegment.parameter $key $(← parameterSyntax term))
    `(({ segments := [$segments.toArray,*], query := [$query.toArray,*] } : UriPath))

end Forms.Model
