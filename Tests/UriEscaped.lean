module

import Forms.Model.UriEscaped
public import Forms.Model.UriSyntax
public meta import Forms.Deriving.FinEnum

public section
namespace Tests.UriEscaped
open Forms.Model

example : UriEscaped := { value := "left-right_1.0~" }

/--
error: could not synthesize default value for field 'valid' of 'Forms.Model.UriEscaped' using tactics
---
error: Tactic `decide` proved that the proposition
  Uri.isEscaped "a b".toList = true
is false
-/
#guard_msgs (error) in
example : UriEscaped := { value := "a b" }

private inductive Kind where
  | invoice
  | order
  deriving DecidableEq, FinEnum

private instance : ToUriEscaped Kind where
  toUriEscaped
    | .invoice => { value := "invoice" }
    | .order => { value := "order" }

private def check (message : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError message)

/-- error: A URI path must start with `/` -/
#guard_msgs (error) in
example : UriEscapedPath := uri!"api"

/-- error: "a b" needs escaping; interpolate it instead -/
#guard_msgs (error) in
example : UriEscapedPath := uri!"/a b"

/-- error: An interpolated value must be a whole segment -/
#guard_msgs (error) in
example : UriEscapedPath := uri!"/count{(1 : Nat)}"

/--
error: failed to synthesize instance of type class
  UriPathValue String

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (error) in
example : UriEscapedPath := uri!"/search/{"free text"}"

/-- error: A query key cannot be interpolated -/
#guard_msgs (error) in
example : UriEscapedPath := uri!"/a?{"k"}=1"

/-- error: A query parameter needs `key=value` -/
#guard_msgs (error) in
example : UriEscapedPath := uri!"/a?flag"

/-- error: A list parameter must be a query value -/
#guard_msgs (error) in
example : UriPath := uriPath!"/a/{List Nat}"

private abbrev searchPath : UriPath := uriPath!"/search/{Kind}?page={Nat}&size=20&kind={List Kind}"

example : searchPath.Function = (Kind → Nat → List Kind → UriEscapedPath) := rfl

private abbrev documentPath : UriPath := uriPath!"/documents/{Kind}/{Uuid}"

private abbrev pagePath : UriPath := uriPath!"/pages/{Nat}"

example : pagePath.Function = (Nat → UriEscapedPath) := rfl

example : documentPath.Function = (Kind → Uuid → UriEscapedPath) := rfl

example : (uriPath!"").Function = UriEscapedPath := rfl

def run : IO Unit := do
  let uuid : Uuid := { value := "0b6c2a4e-8f3d-4c1a-9e7b-5d2f1a3c4b6e", canonical := by decide }
  check "UriPath rendering changed"
    (toString (documentPath.render .invoice uuid) ==
      "/documents/invoice/0b6c2a4e-8f3d-4c1a-9e7b-5d2f1a3c4b6e")
  check "Empty UriPath must render empty" (toString ((uriPath!"").render) == "")
  for text in ["", "/", "/api/submit", "/a//b"] do
    check s!"UriEscapedPath must roundtrip {text}"
      ((UriEscapedPath.ofString? text).map toString == some text)
  for text in ["api", "/a b"] do
    check s!"UriEscapedPath must reject {text}" (UriEscapedPath.ofString? text).isNone
  check "Nat must render as decimal digits" ((toUriEscaped (1203 : Nat)).value == "1203")
  check "Nat page path rendering changed" (toString (pagePath.render 7) == "/pages/7")
  check "UriPath query rendering changed"
    (toString (searchPath.render .order 2 [.invoice, .order]) ==
      "/search/order?page=2&size=20&kind=invoice&kind=order")
  check "Empty list query parameter must be left out"
    (toString (searchPath.render .order 2 []) == "/search/order?page=2&size=20")
  let ids : List Nat := [1, 2, 3]
  check "List query values must repeat the key"
    (toString (uri!"/a?id={ids}&x=y") == "/a?id=1&id=2&id=3&x=y")
  let none' : Option Nat := none
  check "uri! path values must render like uriPath!"
    (toString (uri!"/documents/{Kind.invoice}/{uuid}/{(7 : Nat)}?q={"a b"}") ==
      "/documents/invoice/0b6c2a4e-8f3d-4c1a-9e7b-5d2f1a3c4b6e/7?q=a%20b")
  check "Absent query values must be left out"
    (toString (uri!"/a?x={none'}&y={some (1 : Nat)}") == "/a?y=1")
  check "Strings must be percent-encoded"
    ((toUriEscaped "a b/é%").value == "a%20b%2F%C3%A9%25")
  for text in ["/a?x=1", "/a?x=1&y=", "?x=1", "/a%20b?q=%C3%A9"] do
    check s!"UriEscapedPath must roundtrip {text}"
      ((UriEscapedPath.ofString? text).map toString == some text)
  for text in ["/a?", "/a?x", "/a?x=1&&y=2", "/a?x=1?", "/a%2", "/a%zz"] do
    check s!"UriEscapedPath must reject {text}" (UriEscapedPath.ofString? text).isNone
  IO.println "PASS UriPath rendering"

end Tests.UriEscaped
