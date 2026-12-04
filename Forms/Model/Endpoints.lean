module

public import Forms.Model.Remote
public meta import Forms.Deriving.FinEnum
public meta import Forms.Model.UriEscaped

@[expose] public section
namespace Forms.Model
open Lean

/-- `at POST "/path/{field}?key={field}"`; the method is `GET` unless given. Each `{field}` names a
field of the input, which then is not part of the body. A query field may be an `Option`, left out
when `none`, or a `List`, repeating its key. GET calls have no body, so every field of their input
must appear in the path or query. -/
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
  input : Term
  output : Term
  method : EndpointMethod
  path : StrLit
  parts : List PathPart
  query : List QueryPart

macro doc:(docComment)? "endpoints " name:ident " where" cases:endpointCase* : command => do
  let parsed : Array EndpointCase ← cases.mapM fun
    | case@`(endpointCase| $[$caseDoc]? | $ctor:ident : $type at $[$method]? $path) => do
      let (input, output) ← match (⟨Parser.Term.dropParens type⟩ : Term) with
        | `($input → $output) => pure (input, output)
        | _ => pure (← `(Unit), type)
      if let `($_ → $_) := (⟨Parser.Term.dropParens output⟩ : Term) then
        Macro.throwErrorAt output "endpoints take one input; use a structure"
      let method ← match method with
        | none => pure .get
        | some method => match method.getId with
          | `GET => pure .get
          | `POST => pure .post
          | _ => Macro.throwErrorAt method "The method must be GET or POST"
      let (parts, query) ← pathParts path
      pure {
        ref := case
        doc := caseDoc
        ctor
        input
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
  let signatures ← parsed.mapM fun endpoint => withRef endpoint.ref
    `(Parser.Term.matchAltExpr|
      | $(qualified endpoint.ctor):ident =>
        { Input := $endpoint.input, Output := $endpoint.output })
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
  let value := mkIdent `endpointInput
  let field (name : String) := mkIdent (`endpointInput ++ .mkSimple name)
  let patterns ← parsed.mapM fun endpoint => do
    let parts ← endpoint.parts.toArray.mapM fun
      | .static text => `(some ({ value := $(quote text) } : UriEscaped))
      | .field _ => `(none)
    `(Parser.Term.matchAltExpr| | $(qualified endpoint.ctor):ident => [$parts,*])
  let paths ← parsed.mapM fun endpoint => do
    let segments ← endpoint.parts.toArray.mapM fun
      | .static text => `(({ value := $(quote text) } : UriEscaped))
      | .field name => `(toUriEscaped $(field name))
    let query ← endpoint.query.toArray.mapM fun parameter => do
      let key ← `(({ value := $(quote parameter.key) } : UriEscaped))
      match parameter.value with
      | .static text => `([({ key := $key, value := { value := $(quote text) } } : UriQueryParameter)])
      | .field name =>
        `((toUriQueryValues $(field name)).map fun value => ({ key := $key, value } : UriQueryParameter))
    `(Parser.Term.matchAltExpr|
      | $(qualified endpoint.ctor):ident => fun ($value : $endpoint.input) =>
        ({ segments := [$segments,*], query := [$query,*].flatten } : UriEscapedPath))
  let bodies ← parsed.mapM fun endpoint => do
    let names := (pathFields endpoint ++ (queryFields endpoint).map (·.2)).toArray.map
      fun name => quote (k := `term) name
    let body ← match endpoint.method with
      | .get => `(none)
      | .post => `(some (Api.withoutFields (Lean.toJson $value) [$names,*]))
    `(Parser.Term.matchAltExpr|
      | $(qualified endpoint.ctor):ident => fun ($value : $endpoint.input) => $body)
  let decoders ← parsed.mapM fun endpoint => do
    let names := pathFields endpoint
    let parameters := names.toArray.mapIdx fun index _ => mkIdent (.mkSimple s!"parameter{index}")
    let body := mkIdent `endpointBody
    let query := mkIdent `_endpointQuery
    if endpoint.method == .get then
      -- Without a body, the path and query hold every field: build the input directly.
      let pathValues ← parameters.mapM fun parameter => `(fromUriEscaped? $parameter)
      let queryValues ← (queryFields endpoint).toArray.mapM fun (key, _) =>
        `(fromUriQueryValues? (Api.queryValues { value := $(quote key) } $query))
      let fieldNames := (names ++ (queryFields endpoint).map (·.2)).toArray.map fun name =>
        mkIdent (.mkSimple name)
      let decodedNames := fieldNames.mapIdx fun index _ => mkIdent (.mkSimple s!"decoded{index}")
      let result ← if fieldNames.isEmpty then `(some (⟨⟩ : $endpoint.input))
        else `(some ({ $[$fieldNames:ident := $decodedNames],* } : $endpoint.input))
      let decoded ← ((pathValues ++ queryValues).zip decodedNames).foldrM (init := result)
        fun (decode, decodedName) rest => `(($decode).bind fun $decodedName => $rest)
      return ← `(Parser.Term.matchAltExpr|
        | $(qualified endpoint.ctor):ident => fun endpointParameters $query _endpointReceived =>
          match endpointParameters with
          | [$parameters,*] => $decoded
          | _ => none)
    let decoded ← `((Lean.fromJson? $body : Except String $endpoint.input).toOption)
    let decoded ← (queryFields endpoint).foldrM (init := decoded) fun (key, name) rest =>
      `((Api.withQueryField $body $(quote name) (fun ($value : $endpoint.input) => $(field name))
          { value := $(quote key) } $query).bind
        fun $body => $rest)
    let decoded ← (names.zip parameters.toList).foldrM (init := decoded) fun (name, parameter) rest =>
      `((Api.withField $body $(quote name) (fun ($value : $endpoint.input) => $(field name)) $parameter).bind
        fun $body => $rest)
    `(Parser.Term.matchAltExpr|
      | $(qualified endpoint.ctor):ident => fun endpointParameters $query endpointReceived =>
        let $body := endpointReceived.getD (Lean.Json.mkObj [])
        match endpointParameters with
        | [$parameters,*] => $decoded
        | _ => none)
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
    decode := fun $decoders:matchAlt*
    path_matches := by
      intro named
      cases named <;> intro _ <;> simp [UriPattern.matches, UriPattern.parameters?]
    disjoint := by decide +kernel)
  `($type:command
    $implementation:command
    $definition:command
    $api:command)

end Forms.Model
