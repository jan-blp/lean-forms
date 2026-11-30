module

public import Forms.ExampleForms.BusinessPartners
public import Forms.Runtime.ServerForm

@[expose] public section
namespace Forms.ExampleForms
open Forms.Model Forms.Runtime

def BusinessPartners.serverCheck
  (raw : BusinessPartnerSelection.Raw)
  : Except Feedback.ServerError BusinessPartnerSelection.Raw :=
  let reject (message : String) : Except Feedback.ServerError BusinessPartnerSelection.Raw :=
    let error : Error raw :=
      { message, targets := locations[BusinessPartnerSelection.Field.partner] }
    .error (.reject error [])
  match raw.partner with
  | none => .ok raw
  | some partner =>
    match candidates.find? (·.reference.id == partner.id) with
    | none => reject "Choose a listed business partner."
    | some candidate =>
      match availability candidate with
      | .enabled => .ok raw
      | .disabled reason => reject reason

end Forms.ExampleForms
