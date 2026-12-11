module

public import Forms.Model.Endpoints

@[expose] public section

open Forms.Model
namespace Tests.Endpoints

endpoints Parenthesized where
  | read : ((Unit → String → Nat)) at POST "/read"
  | ping : (Nat) at "/ping"

example : (Api.signature Parenthesized.read).Params = Unit := rfl
example : (Api.signature Parenthesized.read).Body = some String := rfl
example : (Api.signature Parenthesized.read).Output = Nat := rfl
example : (Api.signature Parenthesized.ping).Params = Unit := rfl
example : (Api.signature Parenthesized.ping).Body = none := rfl
example : (Api.signature Parenthesized.ping).Function Bool = (Unit → Bool) := rfl
example : (Api.signature Parenthesized.read).Function Bool = (Unit → String → Bool) := rfl
example : (Api.signature Parenthesized.ping).Output = Nat := rfl
example : Api.method Parenthesized.read = .post := rfl
example : Api.method Parenthesized.ping = .get := rfl

endpoints Shadowed where
  | String : Unit → String → Nat at POST "/string"
  | Nat : Unit → Nat → String at POST "/nat"

example : (Shadowed.signature Shadowed.String).Body = some String := rfl
example : (Shadowed.signature Shadowed.String).Output = Nat := rfl
example : (Api.signature Shadowed.Nat).Body = some Nat := rfl
example : (Api.signature Shadowed.Nat).Output = String := rfl

endpoints Nested.Shadowed where
  | String : (Unit → String → Nat) at POST "/nested"

example : (Api.signature Nested.Shadowed.String).Body = some String := rfl
example : (Api.signature Nested.Shadowed.String).Output = Nat := rfl

/-- error: endpoints take parameters and a body; use structures -/
#guard_msgs in
endpoints Curried where
  | read : (Unit → String → (Nat → Bool)) at POST "/curried"

/-- error: GET calls have no body -/
#guard_msgs in
endpoints Embodied where
  | read : Unit → String → Nat at GET "/embodied"

/-- error: duplicate path /same -/
#guard_msgs in
endpoints Duplicated where
  | first : Nat at "/same"
  | second : String at "/same"

inductive Shelf where
  | top
  | bottom
  deriving DecidableEq, FinEnum, Lean.ToJson, Lean.FromJson

instance : ToUriEscaped Shelf where
  toUriEscaped
    | .top => { value := "top" }
    | .bottom => { value := "bottom" }

structure Item where
  shelf : Shelf
  text : String

structure Located where
  shelf : Shelf

structure Note where
  text : String
  deriving Lean.ToJson, Lean.FromJson

endpoints Parameterized where
  | item : Located → Note → Nat at POST "/items/{shelf}"
  | items : Nat at "/items"

example : (Api.pattern Parameterized.item).length = 2 := rfl

endpoints Rest where
  | read : Item → Nat at GET "/items/{shelf}?text={text}"
  | write : Located → Note → Nat at POST "/items/{shelf}"

example : Api.method Rest.read = .get := rfl
example : Api.method Rest.write = .post := rfl

structure Untyped where
  shelf : Shelf

endpoints NoJson where
  | read : Untyped → Nat at GET "/untyped/{shelf}"
  | write : Untyped → Nat at POST "/untyped/{shelf}"

example : (Api.signature NoJson.write).Body = none := rfl


-- Endpoint path fields need a `UriPathValue`: a `Uuid`, `Nat` or enum, but not free text.
example : UriPathValue Shelf := inferInstance

structure Numbered where
  shelf : Shelf
  position : Nat

endpoints Positions where
  | read : Numbered → Nat at "/shelves/{shelf}/{position}"

example : UriPathValue Nat := inferInstance
example : UriPathValue Uuid := inferInstance

/--
error: failed to synthesize instance of type class
  UriPathValue String

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : UriPathValue String := inferInstance

/-- error: Fields missing: `text` -/
#guard_msgs in
endpoints Incomplete where
  | read : Item → Nat at GET "/incomplete/{shelf}"

/-- error: Fields missing: `text` -/
#guard_msgs in
endpoints IncompletePost where
  | write : Item → Note → Nat at POST "/incomplete/{shelf}"

/-- error: The method must be GET or POST -/
#guard_msgs in
endpoints Patched where
  | patch : Nat at PATCH "/patch"

/-- error: A query parameter needs `key=value` -/
#guard_msgs in
endpoints Flagged where
  | read : Nat at GET "/read?flag"

/-- error: An endpoint path must start with `/` -/
#guard_msgs in
endpoints Relative where
  | read : Nat at "read"

/-- error: "a b" needs escaping -/
#guard_msgs in
endpoints Unescaped where
  | read : Nat at "/a b"

/-- error: A path parameter needs a field name -/
#guard_msgs in
endpoints Unnamed where
  | read : Item → Nat at "/items/{}"

/-- error: path /items/latest overlaps /items/{shelf} -/
#guard_msgs in
endpoints Overlapping where
  | item : Item → Nat at "/items/{shelf}"
  | latest : Nat at "/items/latest"

end Tests.Endpoints
