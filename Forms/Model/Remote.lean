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

/-- `Params` travel in the path and query, `Body` as JSON; `Body` is `none` for calls without one. -/
structure Api.Signature where
  Params : Type
  Body : Option Type
  Output : Type
  [outputToJson : ToJson Output]
  [outputFromJson : FromJson Output]

attribute [instance]
  Api.Signature.outputToJson
  Api.Signature.outputFromJson

/-- The body, `Unit` for calls without one. -/
@[reducible] def Api.Signature.BodyValue (signature : Api.Signature) : Type :=
  match signature.Body with
  | none => Unit
  | some body => body

/-- `Params → Body → result`, without `Body` for calls without one. -/
@[reducible] def Api.Signature.Function (signature : Api.Signature) (result : Type) : Type :=
  match signature.Body with
  | none => signature.Params → result
  | some body => signature.Params → body → result

def Api.Signature.curry
  {result : Type}
  : (signature : Api.Signature) → (signature.Params → signature.BodyValue → result) →
    signature.Function result
  | { Body := none, .. }, call => fun params => call params ()
  | { Body := some _, .. }, call => fun params body => call params body

def Api.Signature.uncurry
  {result : Type}
  : (signature : Api.Signature) → signature.Function result →
    signature.Params → signature.BodyValue → result
  | { Body := none, .. }, call => fun params () => call params
  | { Body := some _, .. }, call => fun params body => call params body

/-- Calls send the signature's parameters in the endpoint's path and query, and its body as JSON,
and decode its output. -/
class Api (endpoint : Type) [FinEnum endpoint] where
  signature : endpoint → Api.Signature
  method : endpoint → HttpMethod
  pattern : endpoint → UriPattern
  path : (named : endpoint) → (signature named).Params → UriEscapedPath
  /-- `none` for calls without a body. -/
  body : (named : endpoint) → (signature named).BodyValue → Option Json
  /-- Rebuilds the parameters from the path parameters and the query. -/
  decodeParams : (named : endpoint) → List UriEscaped → List UriQueryParameter →
    Option (signature named).Params
  /-- Rebuilds the body; the received body is `none` when the request has none. -/
  decodeBody : (named : endpoint) → Option Json → Option (signature named).BodyValue
  path_matches : ∀ named params, (pattern named).matches (path named params)
  disjoint : (FinEnum.toList endpoint).Pairwise fun first second =>
    method first != method second || !(pattern first).overlaps (pattern second)

/-- The values of every query parameter with the key. -/
def Api.queryValues (key : UriEscaped) (query : List UriQueryParameter) : List UriEscaped :=
  query.filterMap fun parameter => if parameter.key = key then some parameter.value else none

structure Api.Call (endpoint : Type) [FinEnum endpoint] [Api endpoint] where
  named : endpoint
  params : (Api.signature named).Params
  body : (Api.signature named).BodyValue

def Api.Call.request
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (call : Api.Call endpoint)
  : HttpRequest :=
  { method := Api.method call.named
    url := Api.path call.named call.params
    body := (Api.body call.named call.body).map (·.compress) }

/-- Takes the parameters, then the body unless the call has none. -/
def Api.request
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (named : endpoint)
  : (Api.signature named).Function HttpRequest :=
  (Api.signature named).curry fun params body => Api.Call.request { named, params, body }

/-- Takes the parameters, then the body unless the call has none. -/
def Api.source
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (named : endpoint)
  : (Api.signature named).Function (Source (Api.signature named).Output) :=
  (Api.signature named).curry fun params body =>
    .fetch (Api.Call.request { named, params, body }) fromJson?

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
    let params ← Api.decodeParams named parameters request.url.query
    let body ← Api.decodeBody named body
    return ⟨named, params, body⟩

def Api.serve
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (handle : (named : endpoint) → (Api.signature named).Function (Option (Api.signature named).Output))
  (request : HttpRequest)
  : Option Json := do
  let call ← Api.parse (endpoint := endpoint) request
  let output ← (Api.signature call.named).uncurry (handle call.named) call.params call.body
  return toJson output

end Forms.Model
