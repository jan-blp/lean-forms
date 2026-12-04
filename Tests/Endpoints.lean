module

public import Forms.Model.Endpoints

@[expose] public section

open Forms.Model
namespace Tests.Endpoints

endpoints Parenthesized where
  | read : ((String → Nat)) at POST "/read"
  | ping : (Nat) at "/ping"

example : (Api.signature Parenthesized.read).Input = String := rfl
example : (Api.signature Parenthesized.read).Output = Nat := rfl
example : (Api.signature Parenthesized.ping).Input = Unit := rfl
example : (Api.signature Parenthesized.ping).Output = Nat := rfl
example : Api.method Parenthesized.read = .post := rfl
example : Api.method Parenthesized.ping = .get := rfl

endpoints Shadowed where
  | String : String → Nat at POST "/string"
  | Nat : Nat → String at POST "/nat"

example : (Shadowed.signature Shadowed.String).Input = String := rfl
example : (Shadowed.signature Shadowed.String).Output = Nat := rfl
example : (Api.signature Shadowed.Nat).Input = Nat := rfl
example : (Api.signature Shadowed.Nat).Output = String := rfl

endpoints Nested.Shadowed where
  | String : (String → Nat) at POST "/nested"

example : (Api.signature Nested.Shadowed.String).Input = String := rfl
example : (Api.signature Nested.Shadowed.String).Output = Nat := rfl

/-- error: endpoints take one input; use a structure -/
#guard_msgs in
endpoints Curried where
  | read : (String → (Nat → Bool)) at "/curried"

/-- error: duplicate path /same -/
#guard_msgs in
endpoints Duplicated where
  | first : Nat at "/same"
  | second : String at "/same"

structure Item where
  id : Nat
  text : String
  deriving Lean.ToJson, Lean.FromJson

endpoints Parameterized where
  | item : Item → Nat at POST "/items/{id}"
  | items : Nat at "/items"

example : (Api.pattern Parameterized.item).length = 2 := rfl

endpoints Rest where
  | read : Item → Nat at GET "/items/{id}?text={text}"
  | write : Item → Nat at POST "/items/{id}"

example : Api.method Rest.read = .get := rfl
example : Api.method Rest.write = .post := rfl

structure Untyped where
  id : Nat

endpoints NoJson where
  | read : Untyped → Nat at GET "/untyped/{id}"

/-- error: Fields missing: `text` -/
#guard_msgs in
endpoints Incomplete where
  | read : Item → Nat at GET "/incomplete/{id}"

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

/-- error: path /items/latest overlaps /items/{id} -/
#guard_msgs in
endpoints Overlapping where
  | item : Item → Nat at "/items/{id}"
  | latest : Nat at "/items/latest"

end Tests.Endpoints
