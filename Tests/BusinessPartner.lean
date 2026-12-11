module

import Forms.ExampleForms.BusinessPartner
meta import Forms.ExampleForms.BusinessPartner

namespace Tests.BusinessPartner
open Lean Forms.Model Forms.ExampleForms

private def document : Uuid := ⟨"123e4567-e89b-12d3-a456-426614174000", by decide⟩

private def pageUrl :=
  "/api/prediction-lookup/123e4567-e89b-12d3-a456-426614174000/oneunlinked/" ++
  "BusinessPartnerWithMetadataAndDetails/BusinessPartnerWithMetadataAndDetails/" ++
  "00000000-0000-0000-0000-000000000000?listStart=0&listCount=20"

#guard toString (BusinessPartner.request document "").url == pageUrl

#guard toString (BusinessPartner.request document "A&B+C / café?").url ==
    pageUrl ++ "&search=A%26B%2BC%20%2F%20caf%C3%A9%3F"

private def page (values : Json) : Json := Json.mkObj [("Values", values), ("HasMore", .bool true)]

private def row (id : String) (disabled : Bool) : Json :=
  Json.mkObj [("Id", .str id), ("DisplayValue", .str "Partner"), ("Disabled", .bool disabled)]

private def active := row document.value.toUpper false
private def blocked := row "123e4567-e89b-12d3-a456-426614174001" true
private def duplicate := row document.value true

#guard (BusinessPartner.decodeResults (page (.arr #[active, blocked]))).toOption.any fun result =>
  result.more && result.found.map (·.details) == [.active, .blocked] &&
    result.found.head?.map (·.reference) == some { id := document, displayText := "Partner" }

#guard (BusinessPartner.decodeResults (page .null)).toOption.any (·.found.isEmpty)
#guard (BusinessPartner.decodeResults (page (.arr #[active, duplicate]))).isOk == false
#guard (BusinessPartner.decodeResults (page (.arr #[row "bad" false]))).isOk == false
#guard (BusinessPartner.decodeResults (page (.arr #[Json.mkObj [
  ("Id", toJson document), ("DisplayValue", .str "Partner")]]))).isOk == false
#guard (BusinessPartner.decodeResults (Json.mkObj [("Values", .arr #[])])).isOk == false
