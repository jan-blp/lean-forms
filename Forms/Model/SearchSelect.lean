module

public import Forms.Model.Component

@[expose] public section
namespace Forms.Model
open Lean

instance : Key LookupKey where
  encode key := "k" ++ key.value
  decode text := if text.startsWith "k" then some { value := (text.drop 1).copy } else none
  decode_encode key := by
    cases key
    simp [← String.toList_inj, String.toList_copy_drop]
  encode_ne_empty key := by simp

instance {Key : Type} [Forms.Model.Key Key] : Forms.Model.Key (Option Key) where
  encode
    | none => "n"
    | some key => "s" ++ Forms.Model.Key.encode key
  decode text :=
    if text = "n" then some none
    else if text.startsWith "s" then (Forms.Model.Key.decode (text.drop 1).copy).map some
    else none
  decode_encode key := by
    cases key with
    | none => simp
    | some key =>
      have prefixed : "s" ++ Forms.Model.Key.encode key ≠ "n" := by
        intro same
        simpa using congrArg String.toList same
      have dropped :
          (("s" ++ Forms.Model.Key.encode key).drop 1).copy = Forms.Model.Key.encode key := by
        simp [← String.toList_inj, String.toList_copy_drop]
      simp [prefixed, dropped, Forms.Model.Key.decode_encode]
  encode_ne_empty key := by
    cases key with
    | none => simp
    | some key => simp

def Reference.idText {Key : Type} [ToJson Key] (reference : Reference Key) : String :=
  let json := toJson reference.id
  match json with
  | .str text => text
  | .null
  | .bool _
  | .num _
  | .arr _
  | .obj _ => json.compress

structure SearchChoices (Key : Type) [ToJson Key] where
  references : List (Reference Key)
  keys_nodup : (references.map Reference.wireKey).Nodup

def SearchChoices.of
  {Key Details : Type}
  [ToJson Key]
  (results : LookupResults Key Details)
  : SearchChoices Key where
  references := results.found.map (·.reference)
  keys_nodup := by
    rw [List.map_map]
    exact results.keys_nodup

def SearchChoices.label
  {Key : Type}
  [ToJson Key]
  (choices : SearchChoices Key)
  (reference : Reference Key)
  : String :=
  if 1 < (choices.references.map (·.displayText)).count reference.displayText then
    s!"{reference.displayText} ({reference.idText})"
  else reference.displayText

def SearchChoices.options
  {Key : Type}
  [ToJson Key]
  (choices : SearchChoices Key)
  : SelectOptions (Option LookupKey) (Option (Reference Key)) :=
  let option (label : Reference Key → String) (reference : Reference Key) :
      SelectOption (Option LookupKey) (Option (Reference Key)) :=
    { key := some reference.wireKey, label := label reference, start := some reference }
  have keys_nodup (label : Reference Key → String) :
      ((choices.references.map (option label)).map SelectOption.key).Nodup := by
    simpa [Function.comp_def] using choices.keys_nodup.map (Option.some_injective _)
  if labels_nodup : ((choices.references.map (option choices.label)).map SelectOption.label).Nodup
  then { options := choices.references.map (option choices.label)
         keys_nodup := keys_nodup choices.label
         labels_nodup }
  else { options := choices.references.map (option (·.wireKey.value))
         keys_nodup := keys_nodup (·.wireKey.value)
         labels_nodup := by
           have value_injective : Function.Injective LookupKey.value := by
             intro first second same
             cases first
             cases second
             simp_all
           simpa [Function.comp_def] using choices.keys_nodup.map value_injective }

def SearchChoices.availability
  {Key Details : Type}
  [ToJson Key]
  (results : LookupResults Key Details)
  (available : LookupCandidate Key Details → OptionAvailability)
  (option : SelectOption (Option LookupKey) (Option (Reference Key)))
  : OptionAvailability :=
  match results.found.find? (fun candidate => decide (some candidate.wireKey = option.key)) with
  | some candidate => available candidate
  | none => .enabled

def SearchChoices.found
  {Key Details : Type}
  [ToJson Key]
  : Status (LookupResults Key Details) → LookupResults Key Details
  | .ready results => results
  | .loading
  | .failed _ => .empty

def SearchChoices.note
  {Key Details : Type}
  [ToJson Key]
  (label : String)
  : Status (LookupResults Key Details) → Option String
  | .loading => some "Searching…"
  | .failed message => some s!"Could not search: {message}"
  | .ready results =>
    if results.more then some "Keep typing to narrow the list."
    else if results.found.isEmpty then some s!"No matches. Choose a listed {label.toLower}."
    else none

/-- Searches as the user types and chooses among the matches, drawn as one combobox. -/
def Component.searchSelect
  {Γ : Context}
  {α Key Details : Type}
  [ToJson Key]
  [DecidableEq Key]
  [DecidableEq Details]
  (path : Path α (Option (Reference Key)))
  (label : Computation Γ α String)
  (search : Computation Γ α ((searchText : String) → Source (LookupResults Key Details)))
  (availability : Computation Γ α (LookupCandidate Key Details → OptionAvailability))
  : Component Γ α :=
  let searched : Renaming Γ (⟨.readOnly, Status (LookupResults Key Details)⟩ ::
      ⟨.writable, String⟩ :: Γ) := fun ref => .there (.there ref)
  let status : Computation (⟨.readOnly, Status (LookupResults Key Details)⟩ ::
      ⟨.writable, String⟩ :: Γ) α (Status (LookupResults Key Details)) :=
    { inputs := inputs[.ui .here], run := id }
  .present <|
    .bind "" <|
      .own (Component.loadStatus
          (search.rename Renaming.shift <*> { inputs := inputs[.ui .here], run := id })) <|
        .ownText (.var (.there .here)) (label.rename searched) (.whileTyping (.formatted .plain)) <|
          .ownChoice (.path path) (label.rename searched)
            { inputs := inputs[.ui .here]
              run := fun status => (SearchChoices.of (SearchChoices.found status)).options }
            (Option.map Reference.wireKey)
            ((fun available status =>
                SearchChoices.availability (SearchChoices.found status) available)
              <$> availability.rename searched <*> status) <|
            .own (Component.computed (.const "")
                ((fun label status => (SearchChoices.note label status).getD "")
                  <$> label.rename searched <*> status)) <|
              .own (Component.visibleWhen { inputs := inputs[path], run := Option.isSome }
                  (.button "Clear" (Action.write path (.const none)))) <|
                .arrange
                  ((fun label status chosen => .group none .plain [
                      .combobox (.there (.there (.there .here))) (.there (.there .here))
                        (chosen.map (·.displayText))
                        ((SearchChoices.note label status).toList.map fun _ =>
                          .place (.there .here)),
                      .place .here])
                    <$> label.rename (fun ref => .there (.there (searched ref)))
                    <*> status.rename (fun ref => .there (.there ref))
                    <*> { inputs := inputs[path], run := id })

abbrev Component.lookup
  {Γ : Context}
  {α Key Details : Type}
  [ToJson Key]
  [DecidableEq Key]
  [DecidableEq Details]
  (path : Path α (Option (Reference Key)))
  (label : Computation Γ α String)
  (search : Computation Γ α ((searchText : String) → Source (LookupResults Key Details)))
  (availability : Computation Γ α (LookupCandidate Key Details → OptionAvailability))
  : Component Γ α :=
  .searchSelect path label search availability

end Forms.Model
