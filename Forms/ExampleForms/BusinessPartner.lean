module

public import Forms.Model.Component
public import Forms.Model.SearchSelect
public meta import Forms.Model.Derive
public meta import Forms.Deriving.FinEnum

@[expose] public section
namespace Forms.ExampleForms
open Lean Forms.Model

/-- Web3 marks a partner as disabled without giving a reason. -/
inductive PartnerStanding where
  | active
  | blocked
  deriving DecidableEq, Repr, ToJson, FromJson

/-- The Web3 prediction-lookup entities this form queries. -/
inductive PredictionEntity where
  | businessPartnerWithMetadataAndDetails
  deriving DecidableEq, FinEnum

instance : ToUriEscaped PredictionEntity where
  toUriEscaped
    | .businessPartnerWithMetadataAndDetails => { value := "BusinessPartnerWithMetadataAndDetails" }

structure BusinessPartner where
  documentId : Option Uuid
  partner : Option (Reference Uuid)
  deriving FormModel

structure BusinessPartner.Row where
  Id : Uuid
  DisplayValue : String
  Disabled : Bool
  deriving FromJson

def BusinessPartner.decodeResults
  (json : Json)
  : Except String (LookupResults Uuid PartnerStanding) := do
  let more ← json.getObjValAs? Bool "HasMore"
  let rows ← json.getObjValAs? (Option (List BusinessPartner.Row)) "Values"
  let candidates := (rows.getD []).map fun row =>
    { reference := { id := row.Id, displayText := row.DisplayValue }
      details := if row.Disabled then PartnerStanding.blocked else .active }
  (LookupResults.ofList candidates more).mapError toString

def BusinessPartner.request (documentId : Uuid) (text : String) : HttpRequest :=
  let entity := PredictionEntity.businessPartnerWithMetadataAndDetails
  let page : Uuid := { value := "00000000-0000-0000-0000-000000000000", canonical := by decide }
  let search := if text.isEmpty then none else some text
  let offset := 0
  let size := 20
  { method := .get
    url := uri!"/api/prediction-lookup/{documentId}/oneunlinked/{entity}/{entity}/{page}\
      ?listStart={offset}&listCount={size}&search={search}"
    body := none }

def BusinessPartner.availability
  (candidate : LookupCandidate Uuid PartnerStanding)
  : OptionAvailability :=
  match candidate.details with
  | .active => .enabled
  | .blocked => .disabled "This business partner is blocked."

def BusinessPartner.form : Component [] BusinessPartner.Raw :=
  .group "Business partner lookup" [
    .onChange (fun before after =>
      if before.documentId == after.documentId then 1
      else .write path[BusinessPartner.Field.partner] (.const none)) <|
      .field path[BusinessPartner.Field.documentId] "Document ID" (.optional .uuid),
    .disabledWhen
      { inputs := inputs[path[BusinessPartner.Field.documentId]], run := Option.isNone } <|
      .lookup path[BusinessPartner.Field.partner] "Business partner"
        { inputs := inputs[path[BusinessPartner.Field.documentId]]
          run := fun documentId text => match documentId with
            | some documentId =>
              .fetch (BusinessPartner.request documentId text) BusinessPartner.decodeResults
            | none => .pure .empty }
        (.const BusinessPartner.availability)]

def BusinessPartner.initial : BusinessPartner.Raw := { documentId := none, partner := none }

end Forms.ExampleForms
