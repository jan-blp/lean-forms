module

public import Forms.Model.Remote
public meta import Forms.Deriving.FinEnum
public meta import Forms.Model.UriEscaped

@[expose] public section
namespace Forms.Model
open Lean

/-- `| name : Params → Body → Output at POST "/path/{field}?key={field}"`; the method is `GET`
unless given. Each `{field}` names a field of `Params`, and every field of `Params` must appear in
the path or query. A path field must be a `UriPathValue`. A query field may be an `Option`, left out
when `none`, or a `List`, repeating its key. `Body` is sent as JSON; without it the call has no body,
and takes no body argument. GET calls never have one. `Params` defaults to `Unit` when only the
output is given. -/
syntax endpointCase := ppLine atomic((docComment)? "| ") ident " : " term " at " (ident)? str

private meta inductive PathPart where
  | static (text : String)
  /-- A field of the endpoint's input. -/
  | field (name : String)

private meta def pathPart (path : StrLit) (characters : List Char) : MacroM PathPart :=
  match characters.head?, characters.getLast? with
  | some '{', some '}' =>
    let name := characters.drop 1 |>.dropLast
    if name.isEmpty then Macro.throwErrorAt path "A path parameter needs a field name"
    else pure (.field (String.ofList name))
  | _, _ =>
    if Uri.isEscaped characters then pure (.static (String.ofList characters))
    else Macro.throwErrorAt path s!"{(String.ofList characters).quote} needs escaping"

private meta inductive EndpointMethod where
  | get
  | post
  deriving BEq

private meta structure QueryPart where
  key : String
  value : PathPart

/-- The path parts and the query parts of an endpoint path. -/
private meta def pathParts (path : StrLit) : MacroM (List PathPart × List QueryPart) := do
  let (pathCharacters, queryCharacters) := Uri.splitFirst '?' path.getString.toList
  let parts ← match pathCharacters with
    | '/' :: rest => (Uri.splitFrom '/' [] rest).mapM (pathPart path)
    | _ => Macro.throwErrorAt path "An endpoint path must start with `/`"
  let query ← match queryCharacters with
    | none => pure []
    | some characters => (Uri.splitFrom '&' [] characters).mapM fun parameter =>
      match Uri.splitFirst '=' parameter with
      | (_, none) => Macro.throwErrorAt path "A query parameter needs `key=value`"
      | (key, some value) => do
        unless Uri.isEscaped key && !key.isEmpty do
          Macro.throwErrorAt path s!"{(String.ofList key).quote} is not a query key"
        return { key := String.ofList key, value := ← pathPart path value }
  return (parts, query)

/-- Whether some path fits both, like `UriPattern.overlaps`. -/
private meta def PathPart.overlaps : List PathPart → List PathPart → Bool
  | [], [] => true
  | .static first :: parts, .static second :: others => first == second && PathPart.overlaps parts others
  | .static _ :: parts, .field _ :: others => PathPart.overlaps parts others
  | .field _ :: parts, .static _ :: others => PathPart.overlaps parts others
  | .field _ :: parts, .field _ :: others => PathPart.overlaps parts others
  | [], _ :: _ => false
  | _ :: _, [] => false

private meta structure EndpointCase where
  ref : Syntax
  doc : Option (TSyntax ``Parser.Command.docComment)
  ctor : Ident
  params : Term
  /-- `none` for calls without a body. -/
  body : Option Term
  output : Term
  method : EndpointMethod
  path : StrLit
  parts : List PathPart
  query : List QueryPart

macro doc:(docComment)? "endpoints " name:ident " where" cases:endpointCase* : command => do
  let parsed : Array EndpointCase ← cases.mapM fun
    | case@`(endpointCase| $[$caseDoc]? | $ctor:ident : $type at $[$method]? $path) => do
      let (params, rest) ← match (⟨Parser.Term.dropParens type⟩ : Term) with
        | `($params → $rest) => pure (params, rest)
        | _ => pure (← `(Unit), type)
      let (body, output) ← match (⟨Parser.Term.dropParens rest⟩ : Term) with
        | `($body → $output) => pure (some body, output)
        | _ => pure (none, rest)
      if let `($_ → $_) := (⟨Parser.Term.dropParens output⟩ : Term) then
        Macro.throwErrorAt output "endpoints take parameters and a body; use structures"
      let method ← match method with
        | none => pure .get
        | some method => match method.getId with
          | `GET => pure .get
          | `POST => pure .post
          | _ => Macro.throwErrorAt method "The method must be GET or POST"
      if let (some body, .get) := (body, method) then
        Macro.throwErrorAt body "GET calls have no body"
      let (parts, query) ← pathParts path
      pure {
        ref := case
        doc := caseDoc
        ctor
        params
        body
        output
        method
        path
        parts
        query }
    | _ => Macro.throwUnsupported
  let mut seen : List EndpointCase := []
  for endpoint in parsed do
    for earlier in seen.filter (·.method == endpoint.method) do
      if earlier.path.getString == endpoint.path.getString then
        Macro.throwErrorAt endpoint.path s!"duplicate path {endpoint.path.getString}"
      if PathPart.overlaps earlier.parts endpoint.parts then
        Macro.throwErrorAt endpoint.path
          s!"path {endpoint.path.getString} overlaps {earlier.path.getString}"
    seen := seen ++ [endpoint]
  let qualified (ctor : Ident) := mkIdent (name.getId ++ ctor.getId)
  let ctors ← parsed.mapM fun endpoint =>
    `(Parser.Command.ctor| $[$endpoint.doc:docComment]? | $endpoint.ctor:ident)
  let signatures ← parsed.mapM fun endpoint => withRef endpoint.ref do
    let body ← match endpoint.body with
      | none => `(none)
      | some body => `(some $body)
    `(Parser.Term.matchAltExpr|
      | $(qualified endpoint.ctor):ident =>
        { Params := $endpoint.params, Body := $body, Output := $endpoint.output })
  let pathFields (endpoint : EndpointCase) := endpoint.parts.filterMap fun
    | .field name => some name
    | .static _ => none
  let queryFields (endpoint : EndpointCase) := endpoint.query.filterMap fun
    | { key, value := .field name } => some (key, name)
    | { value := .static _, .. } => none
  let methods ← parsed.mapM fun endpoint => do
    let method ← match endpoint.method with
      | .get => `(HttpMethod.get)
      | .post => `(HttpMethod.post)
    `(Parser.Term.matchAltExpr| | $(qualified endpoint.ctor):ident => $method)
  -- Unhygienic, so that field projections can refer to it.
  let value := mkIdent `endpointParams
  let field (name : String) := mkIdent (`endpointParams ++ .mkSimple name)
  let patterns ← parsed.mapM fun endpoint => do
    let parts ← endpoint.parts.toArray.mapM fun
      | .static text => `(some ({ value := $(quote text) } : UriEscaped))
      | .field _ => `(none)
    `(Parser.Term.matchAltExpr| | $(qualified endpoint.ctor):ident => [$parts,*])
  let paths ← parsed.mapM fun endpoint => do
    let segments ← endpoint.parts.toArray.mapM fun
      | .static text => `(({ value := $(quote text) } : UriEscaped))
      | .field name => `(toUriPathSegment $(field name))
    let query ← endpoint.query.toArray.mapM fun parameter => do
      let key ← `(({ value := $(quote parameter.key) } : UriEscaped))
      match parameter.value with
      | .static text => `([({ key := $key, value := { value := $(quote text) } } : UriQueryParameter)])
      | .field name =>
        `((toUriQueryValues $(field name)).map fun value => ({ key := $key, value } : UriQueryParameter))
    `(Parser.Term.matchAltExpr|
      | $(qualified endpoint.ctor):ident => fun ($value : $endpoint.params) =>
        ({ segments := [$segments,*], query := [$query,*].flatten } : UriEscapedPath))
  let bodies ← parsed.mapM fun endpoint => do
    let body ← match endpoint.body with
      | none => `(fun (_ : Unit) => none)
      | some body => `(fun (endpointBody : $body) => some (Lean.toJson endpointBody))
    `(Parser.Term.matchAltExpr| | $(qualified endpoint.ctor):ident => $body)
  let paramDecoders ← parsed.mapM fun endpoint => do
    let names := pathFields endpoint
    let parameters := names.toArray.mapIdx fun index _ => mkIdent (.mkSimple s!"parameter{index}")
    let query := mkIdent `endpointQuery
    let pathValues ← parameters.mapM fun parameter => `(fromUriPathSegment? $parameter)
    let queryValues ← (queryFields endpoint).toArray.mapM fun (key, _) =>
      `(fromUriQueryValues? (Api.queryValues { value := $(quote key) } $query))
    let fieldNames := (names ++ (queryFields endpoint).map (·.2)).toArray.map fun name =>
      mkIdent (.mkSimple name)
    let decodedNames := fieldNames.mapIdx fun index _ => mkIdent (.mkSimple s!"decoded{index}")
    let result ← withRef endpoint.params <|
      if fieldNames.isEmpty then `(some (⟨⟩ : $endpoint.params))
      else `(some ({ $[$fieldNames:ident := $decodedNames],* } : $endpoint.params))
    let decoded ← ((pathValues ++ queryValues).zip decodedNames).foldrM (init := result)
      fun (decode, decodedName) rest => `(($decode).bind fun $decodedName => $rest)
    `(Parser.Term.matchAltExpr|
      | $(qualified endpoint.ctor):ident => fun endpointParameters $query =>
        match endpointParameters with
        | [$parameters,*] => $decoded
        | _ => none)
  let bodyDecoders ← parsed.mapM fun endpoint => do
    let decode ← match endpoint.body with
      | none => `(fun received => match received with
        | none => some ()
        | some _ => none)
      | some body => `(fun received => received.bind fun json =>
        (Lean.fromJson? json : Except String $body).toOption)
    `(Parser.Term.matchAltExpr| | $(qualified endpoint.ctor):ident => $decode)
  let signature := mkIdent (name.getId ++ `signature)
  let type ← `($[$doc:docComment]? inductive $name where
    $ctors:ctor*
    deriving DecidableEq, FinEnum, Repr)
  -- Elaborate supplied types outside the namespace, so constructors cannot shadow them.
  let implementation ← `(@[expose] def endpointSignature : $name → Api.Signature :=
    fun $signatures:matchAlt*)
  let definition ← `(@[expose] def $signature : $name → Api.Signature := endpointSignature)
  let api ← `(instance : Api $name where
    signature := $signature
    method := fun $methods:matchAlt*
    pattern := fun $patterns:matchAlt*
    path := fun $paths:matchAlt*
    body := fun $bodies:matchAlt*
    decodeParams := fun $paramDecoders:matchAlt*
    decodeBody := fun $bodyDecoders:matchAlt*
    path_matches := by
      intro named
      cases named <;> intro _ <;> simp [UriPattern.matches, UriPattern.parameters?]
    disjoint := by decide +kernel)
  `($type:command
    $implementation:command
    $definition:command
    $api:command)

end Forms.Model
