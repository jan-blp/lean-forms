module

public import Forms.ExampleForms.Registry
public import Forms.Model.Endpoints
public meta import Forms.Model.Remote.Theorems
meta import Forms.Model.Derive
public import Tests.FreshId
public import Tests.Fetch

public section
namespace Tests.Remote
open Lean Forms.Model Forms.Runtime Forms.ExampleForms

structure SupplierDetails where
  requiresPurchaseOrder : Bool
  deriving ToJson, FromJson, DecidableEq

structure SupplierRef where
  id : Nat
  deriving DecidableEq

structure SupplierName where
  name : String
  deriving ToJson, FromJson

endpoints SupplierEndpoint where
  | suppliers : List String at POST "/api/suppliers"
  | supplier : Unit → String → SupplierDetails at POST "/api/supplier"
  | rename : SupplierRef → SupplierName → SupplierDetails at POST "/api/suppliers/{id}"

def supplierDetails : String → Option SupplierDetails
  | "acme" => some ⟨true⟩
  | "globex" => some ⟨false⟩
  | _ => none

@[expose] def SupplierEndpoint.fixture
  : (named : SupplierEndpoint) → named.signature.Function (Option named.signature.Output)
  | .suppliers => fun () => some ["acme", "globex"]
  | .supplier => fun () id => supplierDetails id
  | .rename => fun _ _ => none

private def check (message : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {message}")
  IO.println s!"PASS {message}"

structure Lookup where
  supplier : String
  purchaseOrder : String
  deriving FormModel

private def Lookup.initial : Lookup.Raw := ⟨"acme", ""⟩

instance : DecidableEq (Api.signature SupplierEndpoint.supplier).Output :=
  inferInstanceAs (DecidableEq SupplierDetails)

private def Lookup.form : Component [] Lookup.Raw :=
  .group (label := "Lookup") (children := [
    .field (path := path[Lookup.Field.supplier]) (label := "Supplier") (editor := .text),
    .loadWith
      (source := {
        inputs := inputs[path[Lookup.Field.supplier]]
        run := Api.source SupplierEndpoint.supplier ()
      })
      (body := fun details => .visibleWhen
        (condition := .const details.requiresPurchaseOrder)
        (body := .field
          (path := path[Lookup.Field.purchaseOrder])
          (label := "Purchase order")
          (editor := .text)))])

private abbrev State := ModelForm.State Lookup.form

private def execute (state : State) (input : ModelForm.Event Lookup.Raw) : IO State :=
  IO.ofExcept (ModelForm.execute (model := Lookup) Lookup.form state input)

private def snapshot (state : State) : ModelForm.Snapshot Lookup.Raw :=
  ModelForm.snapshot Lookup.form state

private def control? (state : State) (label : String) : Option Display.Control :=
  (snapshot state).controls.find? (·.label == label)

private def apply (state : State) (label : String) (argument : Input) : IO State := do
  let some control := control? state label | throw (IO.userError s!"FAIL no control {label}")
  execute state (.apply control.key (some argument))

private def fetches (state : State) : List HttpRequest :=
  state.outbox.filterMap fun
    | .fetch fetch => some fetch.request
    | .submit
    | .call _
    | .focus _ => none

private def answer (request : HttpRequest) : Except String Json :=
  (Api.serve SupplierEndpoint.fixture request).elim (.error "Not found.") .ok

/-- Answers every queued request, and the requests their responses queue. -/
private def settle (state : State) : IO State := do
  let mut state := state
  let mut pending := fetches state
  for _ in [0:10] do
    let mut queued := []
    for request in pending do
      state ← execute state (.loaded (← pendingFetch state request) (answer request))
      queued := queued ++ fetches state
    pending := queued
  return state

private def supplier (id : String) : HttpRequest := Api.request SupplierEndpoint.supplier () id

private def suppliers : HttpRequest := Api.request SupplierEndpoint.suppliers ()

private def layoutRequest : HttpRequest := { method := .post, url := uri!"/api/layout", body := none }

private def nameField : Component [] Person.Raw :=
  .field (path := path[Person.Field.name]) (label := "Name") (editor := .text)

private def ageField : Component [] Person.Raw :=
  .field (path := path[Person.Field.age]) (label := "Age") (editor := .natural)

private def ordered (layout : Source (List String)) : Component [] Person.Raw :=
  .loadOr
    (source := .const layout)
    (fallback := .group (label := "") (children := [nameField]))
    (body := fun order => .group (label := "") (children := order.filterMap fun
      | "name" => some nameField
      | "age" => some ageField
      | _ => none))

/-- Loading can remove options while preserving the choice's location and key. -/
private def shippingChoices : Component [] Order.Raw :=
  let pickup : Branch [] Shipping.Raw :=
    .mk Shipping.Constructor.pickup "Pickup" ⟨⟩ (.computed "" (.const ""))
  let standard : Branch [] Shipping.Raw :=
    .mk Shipping.Constructor.standard "Standard" ⟨⟨"", ""⟩⟩ (.computed "" (.const ""))
  .load (.const (.fetch layoutRequest (fromJson? (α := Bool)))) fun
    | .ready _ => .choice path[Order.Field.shipping] "Shipping" [standard]
    | _ => .choice path[Order.Field.shipping] "Shipping" [pickup, standard]

private def labels
  {α : Type}
  (form : Component [] α)
  (value : α)
  (fetchState : FetchState)
  : List String :=
  (ModelView.render form value fetchState [] Env.nil).controls.map (·.label)

private def performIn
  {α : Type}
  (form : Component [] α)
  (fetchState : FetchState)
  (value : α)
  (key : ControlKey)
  (argument : Option Input)
  : Except ModelForm.Rejection α := do
  let invocation ← ((ModelView.decodeKey form fetchState value key argument Env.nil).run' supply).mapError .ofAction
  return invocation.value

def run : IO Unit := do
  check "RemoteApiRoundtrip" ([suppliers, supplier "acme"].all fun request =>
    ((Api.parse (endpoint := SupplierEndpoint) request).map Api.Call.request)
      == some request)
  check "RemoteApiRejects" ([{ suppliers with method := .get }, { suppliers with url := uri!"/api/missing" },
    { supplier "acme" with body := some "1" }].all (Api.parse (endpoint := SupplierEndpoint) · |>.isNone))
  check "RemoteCallWithoutBodySendsNone" (suppliers.body == none)
  let rename := Api.request SupplierEndpoint.rename ({ id := 3 } : SupplierRef) ({ name := "Acme" } : SupplierName)
  check "RemoteParamsAndBodySplit"
    (toString rename.url == "/api/suppliers/3" && rename.body == some "{\"name\":\"Acme\"}" &&
      (Api.parse (endpoint := SupplierEndpoint) rename).map Api.Call.request == some rename)
  check "RemoteBodyIsRequired"
    ((Api.parse (endpoint := SupplierEndpoint) { rename with body := none }).isNone &&
      (Api.parse (endpoint := SupplierEndpoint) { suppliers with body := some "{}" }).isNone)
  let cities := Api.request DeliveryEndpoint.cities ({ country := .switzerland, text := some "z ü" } : CitySearch)
  check "RemotePathParameterRendersInPath"
    (toString cities.url == "/api/countries/switzerland/cities?text=z%20%C3%BC" &&
      cities.method == .get && cities.body == none)
  check "RemotePathParameterRoundtrip"
    (((Api.parse (endpoint := DeliveryEndpoint) cities).map Api.Call.request)
      == some cities)
  check "RemotePathParameterServes" ((Delivery.serve cities).isSome &&
    (Delivery.serve { cities with url := uri!"/api/countries/atlantis/cities?text=z" }).isNone &&
    (Delivery.serve { cities with url := uri!"/api/countries/switzerland/cities?text=a&text=b" }).isNone &&
    (Delivery.serve { cities with method := .post }).isNone)
  let allCities := Api.request DeliveryEndpoint.cities ({ country := .italy, text := none } : CitySearch)
  check "RemoteAbsentQueryParameterIsOmitted" (toString allCities.url == "/api/countries/italy/cities")
  check "RemoteAbsentQueryParameterRoundtrip"
    (((Api.parse (endpoint := DeliveryEndpoint) allCities).map Api.Call.request)
      == some allCities && (Delivery.serve allCities).isSome)
  check "RemotePathParameterScope" ((Api.scope DeliveryEndpoint.cities).contains
    (Api.request DeliveryEndpoint.cities ({ country := .italy, text := none } : CitySearch)))
  let fetch : HttpFetch := { request := supplier "acme", generation := 7 }
  check "RemoteFetchEffectRoundtrip" (match fetchEffect fetch with
    | .fetch id _ => (fetchOfId id).toOption == some fetch
    | .submit _
    | .call ..
    | .focus _ => false)
  let definition := FormDefinition.ofModel Lookup Lookup.form Lookup.initial
  let (opened, _) ← IO.ofExcept (definition.openState (toJson Lookup.initial) supply)
  let opened : State := opened
  check "RemoteOpenFetches" (fetches opened == [supplier "acme"])
  check "RemoteDetailsLoading" (control? opened "Purchase order").isNone
  let purchaseOrder := ControlKey.edit [.field "purchaseOrder"]
  let early ← execute opened (.apply purchaseOrder (some (.text "PO-1")))
  check "RemoteEditBeforeLoadRejects"
    ((snapshot early).ui.rejection == some (toString InvocationError.absent))
  let loaded ← settle opened
  check "RemoteDetailsLoaded" (control? loaded "Purchase order").isSome
  let globex ← apply loaded "Supplier" (.text "globex")
  check "RemoteInputRefetches" (fetches globex == [supplier "globex"])
  let globex ← settle globex
  check "RemoteDetailDrivesVisibility" (control? globex "Purchase order").isNone
  let back ← apply globex "Supplier" (.text "acme")
  check "RemoteRevisitIsCached" (fetches back).isEmpty
  let failed ← execute opened (.loaded (← pendingFetch opened (supplier "acme")) (.error "offline"))
  check "RemoteFailureShown" (match (snapshot failed).view with
    | .stack (children := [_, failure]) .. => failure == .computed "" "Could not load: offline"
    | _ => false)
  let retried ← execute failed .reset
  check "RemoteResetRetries" (fetches retried == [supplier "acme"])
  let person : Person.Raw := ⟨"Ada", 20, true, ⟨"Lambda Lane"⟩⟩
  check "RemoteBindBuildsFromData"
    (labels (ordered (.pure ["age", "name"])) person {} == ["Age", "Name"])
  let pending := ordered (.fetch layoutRequest fromJson?)
  let loadedLayout := respond {} layoutRequest (toJson ["age", "name"])
  check "RemoteFallbackWhileLoading" (labels pending person {} == ["Name"])
  let some fallbackName := (ModelView.render pending person {} [] Env.nil).controls.find? (·.label == "Name")
    | throw (IO.userError "FAIL no fallback control")
  let fallbackName := fallbackName.key
  check "RemoteFallbackEditable"
    ((performIn pending {} person fallbackName (some (.text "Grace"))).toOption.map (·.name)
      == some "Grace")
  check "RemoteBodyAfterLoad" (labels pending person loadedLayout == ["Age", "Name"])
  let renamed (fetchState : FetchState) : Option String :=
    (performIn pending fetchState person fallbackName (some (.text "Grace"))).toOption.map (·.name)
  check "RemoteKeySurvivesLoad" (renamed loadedLayout == some "Grace")
  let otherLayout := respond {} layoutRequest (toJson ["name", "age"])
  check "RemoteReorderedKeepsField" (renamed otherLayout == some "Grace")
  let shippingState := ModelForm.load shippingChoices
    (ModelForm.openState (model := Order) (supply := supply) shippingChoices Order.initial Env.nil)
  let some shipping := (ModelView.render shippingChoices shippingState.value shippingState.fetchState [] Env.nil).controls.head?
    | throw (IO.userError "FAIL no shipping choice")
  check "RemoteFallbackOffersPickup" (match shipping.input with
    | .choice (options := options) .. => options.any (·.value == "pickup")
    | _ => false)
  let shippingState ← IO.ofExcept (ModelForm.execute (model := Order) shippingChoices shippingState
    (.loaded (← pendingFetch shippingState layoutRequest) (.ok (toJson true))))
  check "RemoteLoadedChoiceKeepsKey"
    ((ModelView.render shippingChoices shippingState.value shippingState.fetchState [] Env.nil).controls.any fun control =>
      control.key == shipping.key && match control.input with
        | .choice (options := options) .. => options.map (·.value) == ["standard"]
        | _ => false)
  let rejected ← IO.ofExcept (ModelForm.execute (model := Order) shippingChoices shippingState
    (.apply shipping.key (some (.text "pickup"))))
  check "RemoteRemovedBranchRejectsRecoverably"
    (rejected.ui.rejection == some (toString (InvocationError.unavailableBranch "pickup")) &&
      toJson rejected.value == toJson shippingState.value)
  let recovered ← IO.ofExcept (ModelForm.execute (model := Order) shippingChoices rejected
    (.apply shipping.key (some (.text "standard"))))
  check "RemoteChoiceUsableAfterStaleBranch" recovered.ui.rejection.isNone
  let twice : Component [] Person.Raw := .group (label := "") (children := [nameField, nameField])
  let rendered := ModelView.render twice person {} [] Env.nil
  check "RemoteDuplicateShownOnce"
    (rendered.controls.map (·.label) == ["Name"] && match rendered.view with
      | .stack (children := [.control _, .computed "Name" note]) .. => note == Display.duplicateNote
      | _ => false)
  let late ← execute loaded
    (.loaded { request := supplier "initech", generation := 0 } (.ok Json.null))
  check "RemoteUnrequestedResponseIgnored" !(late.cache.contains (supplier "initech"))

end Tests.Remote
