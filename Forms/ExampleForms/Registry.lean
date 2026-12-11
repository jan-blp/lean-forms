module

public import Forms.ExampleForms.Person
public import Forms.ExampleForms.Order
public import Forms.ExampleForms.Expenses
public import Forms.ExampleForms.Projects
public import Forms.ExampleForms.SharedState
public import Forms.ExampleForms.Outputs
public import Forms.ExampleForms.Presentation
public import Forms.ExampleForms.Scalars
public import Forms.ExampleForms.Selections
public import Forms.ExampleForms.Navigation
public import Forms.ExampleForms.PaymentMethod
public import Forms.ExampleForms.Receipts
public import Forms.ExampleForms.InvoiceEvidence
public import Forms.ExampleForms.Delivery
public import Forms.ExampleForms.BusinessPartners
public import Forms.ExampleForms.FillFromDb
public import Forms.ExampleForms.Swatches
public import Forms.ExampleForms.PrivateState
public import Forms.ExampleForms.Shipping
public import Forms.ExampleForms.ExchangeRate
public import Forms.ExampleForms.BusinessPartner
public import Forms.Runtime.FormDefinition
public import Std.Data.HashMap

@[expose] public section
namespace Forms.ExampleForms
open Forms.Runtime Forms.Model

def paymentMethod : RegisteredForm where
  definition := .ofModel PaymentMethod PaymentMethod.form PaymentMethod.initial
  submitUrl := uri!"/api/submit"

def businessPartners : RegisteredForm where
  definition := .ofModel BusinessPartnerSelection BusinessPartners.form BusinessPartners.initial
  submitUrl := uri!"/api/submit"

def receipts : RegisteredForm where
  definition := .ofModel Receipts Receipts.form Receipts.initial
  submitUrl := uri!"/api/submit"

/-- The first is the default. -/
def forms : List (String × RegisteredForm) := [
  ("person", {
    definition := .ofModel Person Person.form Person.initial
    submitUrl := uri!"/api/submit" }),
  ("order", {
    definition := .ofModel Order Order.form Order.initial
    submitUrl := uri!"/api/submit" }),
  ("expenses", {
    definition := .ofModel ExpenseReport ExpenseReport.focusForm ExpenseReport.initial
    submitUrl := uri!"/api/submit" }),
  ("projects", {
    definition := .ofModel ProjectPlanner ProjectPlanner.form ProjectPlanner.initial
    submitUrl := uri!"/api/submit" }),
  ("shared-state", {
    definition := .ofModel (Collection Nat) SharedState.form SharedState.initial
    submitUrl := uri!"/api/submit" }),
  ("outputs", {
    definition := .ofModel Nat Outputs.single 10
    submitUrl := uri!"/api/submit" }),
  ("nested-outputs", {
    definition := .ofModel (Collection Nat) Outputs.nested Outputs.initial
    submitUrl := uri!"/api/submit" }),
  ("present-table", {
    definition := .ofModel (Collection String) Presentation.tableSummary Outputs.descriptions
     
    submitUrl := uri!"/api/submit" }),
  ("present-tabs", {
    definition := .ofModel Nat Presentation.sharedTabs 0
    submitUrl := uri!"/api/submit" }),
  ("present-notes", {
    definition := .ofModel (Collection String) Presentation.notes Presentation.initialNotes
     
    submitUrl := uri!"/api/submit" }),
  ("scalars", {
    definition := .ofModel Payment Payment.form Payment.initial
    submitUrl := uri!"/api/submit" }),
  ("navigation", {
    definition := .ofModel Person Navigation.form Navigation.initial
    submitUrl := uri!"/api/submit" }),
  ("selections", {
    definition := .ofModel Preferences Preferences.form Preferences.initial
    submitUrl := uri!"/api/submit" }),
  ("payment-method", paymentMethod),
  ("receipts", receipts),
  ("evidence", {
    definition := .ofModel InvoiceHeader InvoiceHeader.form InvoiceHeader.initial
    submitUrl := uri!"/api/submit" }),
  ("delivery", {
    definition := .ofModel Delivery Delivery.form Delivery.initial
    submitUrl := uri!"/api/submit" }),
  ("business-partners", businessPartners),
  ("private-state", {
    definition := .ofModel PrivateState.Shipment PrivateState.form PrivateState.initial
    submitUrl := uri!"/api/submit" }),
  ("parcel", {
    definition := .ofModel Shipping.Parcel Shipping.form Shipping.initial
    submitUrl := uri!"/api/submit" }),
  ("exchange-rate", {
    definition := .ofModel ExchangeRate.Transfer ExchangeRate.form ExchangeRate.initial
    submitUrl := uri!"/api/submit" }),
  ("fill-from-db", {
    definition := .ofModel FillFromDb.Payee FillFromDb.form FillFromDb.initial
    submitUrl := uri!"/api/submit" }),
  ("swatches", {
    definition := .ofModel Swatches.Theme Swatches.form Swatches.initial
    submitUrl := uri!"/api/submit" }),
  ("business-partner", {
    definition := .ofModel BusinessPartner BusinessPartner.form BusinessPartner.initial
    submitUrl := uri!"/api/submit" })]

def api (request : Model.HttpRequest) : Option Lean.Json :=
  (Delivery.serve request).orElse fun () =>
    (BusinessPartners.serve request).orElse fun () =>
      (ExchangeRate.serve request).orElse fun () => FillFromDb.serve request

def registeredForms : Std.HashMap String RegisteredForm := .ofList forms

end Forms.ExampleForms
