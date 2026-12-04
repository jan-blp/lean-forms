module

public import Forms.Model.Basic
public import Forms.Model.UriSyntax
public import Std.Data.HashMap
public import Mathlib.Data.FinEnum

@[expose] public section
namespace Forms.Model
open Lean

inductive HttpMethod where
  | get
  | post
  deriving DecidableEq, Hashable, Repr, ToJson, FromJson

structure HttpRequest where
  method : HttpMethod
  url : UriEscapedPath
  body : Option String
  deriving BEq, Hashable, Repr, ToJson, FromJson

/-- Path segments, with `none` for a parameter. -/
abbrev UriPattern := List (Option UriEscaped)

/-- The segments in the parameters' positions, if `segments` fit the pattern. -/
def UriPattern.parameters? : UriPattern → List UriEscaped → Option (List UriEscaped)
  | [], [] => some []
  | some expected :: pattern, segment :: rest =>
    if expected = segment then UriPattern.parameters? pattern rest else none
  | none :: pattern, segment :: rest => (UriPattern.parameters? pattern rest).map (segment :: ·)
  | [], _ :: _ => none
  | _ :: _, [] => none

/-- Paths whose segments fit the pattern, with any query. -/
def UriPattern.matches (pattern : UriPattern) (url : UriEscapedPath) : Bool :=
  (pattern.parameters? url.segments).isSome

/-- Whether some path fits both patterns. -/
def UriPattern.overlaps : UriPattern → UriPattern → Bool
  | [], [] => true
  | some first :: pattern, some second :: other => first == second && UriPattern.overlaps pattern other
  | some _ :: pattern, none :: other => UriPattern.overlaps pattern other
  | none :: pattern, some _ :: other => UriPattern.overlaps pattern other
  | none :: pattern, none :: other => UriPattern.overlaps pattern other
  | [], _ :: _ => false
  | _ :: _, [] => false

inductive RequestScope where
  | request (request : HttpRequest)
  | endpoint (method : HttpMethod) (pattern : UriPattern)
  deriving BEq, Repr

def RequestScope.contains (scope : RequestScope) (request : HttpRequest) : Bool :=
  match scope with
  | .request target => target == request
  | .endpoint method pattern => request.method == method && pattern.matches request.url

structure HttpFetch where
  request : HttpRequest
  generation : Nat
  deriving BEq, Repr, ToJson, FromJson

structure HttpCall where
  id : Uuid
  request : HttpRequest
  deriving BEq

inductive Source (α : Type) where
  | pure (value : α)
  | fetch (request : HttpRequest) (decode : Json → Except String α)

def Source.request? {α : Type} : Source α → Option HttpRequest
  | .pure _ => none
  | .fetch request _ => some request

inductive HttpRequest.Response where
  | loading (generation : Nat)
  | loaded (response : Json)
  | failed (message : String)

abbrev HttpRequest.Cache := Std.HashMap HttpRequest HttpRequest.Response

inductive Status (α : Type) where
  | loading
  | ready (value : α)
  | failed (message : String)
  deriving DecidableEq

def Source.resolve {α : Type} (cache : HttpRequest.Cache) : Source α → Status α
  | .pure value => .ready value
  | .fetch request decode =>
    match cache[request]? with
    | none => .loading
    | some (.loading _) => .loading
    | some (.failed message) => .failed message
    | some (.loaded response) =>
      match decode response with
      | .ok value => .ready value
      | .error message => .failed message

-- This is needed so that the desired ToJson instance for Unit takes precedence.
attribute [instance high] instToJsonUnit instFromJsonUnit

structure Api.Signature where
  Input : Type
  Output : Type
  [outputToJson : ToJson Output]
  [outputFromJson : FromJson Output]

attribute [instance]
  Api.Signature.outputToJson
  Api.Signature.outputFromJson

/-- Calls send the signature's input in the endpoint's path, query and JSON body, and decode
its output. Fields in the path or query are left out of the body; GET calls have no body. -/
class Api (endpoint : Type) [FinEnum endpoint] where
  signature : endpoint → Api.Signature
  method : endpoint → HttpMethod
  pattern : endpoint → UriPattern
  path : (named : endpoint) → (signature named).Input → UriEscapedPath
  body : (named : endpoint) → (signature named).Input → Option Json
  /-- Rebuilds the input from the path parameters, the query and the body. -/
  decode : (named : endpoint) → List UriEscaped → List UriQueryParameter → Option Json →
    Option (signature named).Input
  path_matches : ∀ named input, (pattern named).matches (path named input)
  disjoint : (FinEnum.toList endpoint).Pairwise fun first second =>
    method first != method second || !(pattern first).overlaps (pattern second)

/-- Puts the field `name`, decoded from a path segment, into the JSON body. -/
def Api.withField
  {input value : Type}
  [FromUriEscaped value]
  [ToJson value]
  (body : Json)
  (name : String)
  (_field : input → value)
  (segment : UriEscaped)
  : Option Json := do
  let decoded : value ← fromUriEscaped? segment
  return body.setObjVal! name (toJson decoded)

/-- The values of every query parameter with the key. -/
def Api.queryValues (key : UriEscaped) (query : List UriQueryParameter) : List UriEscaped :=
  query.filterMap fun parameter => if parameter.key = key then some parameter.value else none

/-- Puts the field `name`, decoded from the values of the query parameters `key`, into the JSON
body. -/
def Api.withQueryField
  {input value : Type}
  [FromUriQueryValues value]
  [ToJson value]
  (body : Json)
  (name : String)
  (_field : input → value)
  (key : UriEscaped)
  (query : List UriQueryParameter)
  : Option Json := do
  let decoded : value ← fromUriQueryValues? (Api.queryValues key query)
  return body.setObjVal! name (toJson decoded)

/-- The JSON object without the fields `names`. -/
def Api.withoutFields (body : Json) (names : List String) : Json :=
  match body with
  | .obj fields => .obj (names.foldl (·.erase ·) fields)
  | .null => .null
  | .bool value => .bool value
  | .num value => .num value
  | .str value => .str value
  | .arr values => .arr values

structure Api.Call (endpoint : Type) [FinEnum endpoint] [Api endpoint] where
  named : endpoint
  input : (Api.signature named).Input

def Api.request
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (named : endpoint)
  (input : (Api.signature named).Input)
  : HttpRequest :=
  { method := Api.method named
    url := Api.path named input
    body := (Api.body named input).map (·.compress) }

def Api.source
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (named : endpoint)
  (input : (Api.signature named).Input)
  : Source (Api.signature named).Output :=
  .fetch (Api.request named input) fromJson?

def Api.scope
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (named : endpoint)
  : RequestScope :=
  .endpoint (Api.method named) (Api.pattern named)

def Api.parse
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (request : HttpRequest)
  : Option (Api.Call endpoint) := do
  let body ← match request.body with
    | none => some none
    | some text => (Json.parse text).toOption.map some
  (FinEnum.toList endpoint).findSome? fun named => do
    guard (request.method == Api.method named)
    let parameters ← (Api.pattern named).parameters? request.url.segments
    let input ← Api.decode named parameters request.url.query body
    return ⟨named, input⟩

def Api.serve
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (handle : (named : endpoint) → (Api.signature named).Input → Option (Api.signature named).Output)
  (request : HttpRequest)
  : Option Json := do
  let call ← Api.parse (endpoint := endpoint) request
  let output ← handle call.named call.input
  return toJson output

end Forms.Model
