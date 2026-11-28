module

public import Forms.Model.SearchSelect

public section
namespace Forms.Model
open Lean

theorem SearchChoices.options_keys
  {Key : Type}
  [ToJson Key]
  (choices : SearchChoices Key)
  : choices.options.options.map SelectOption.key
      = choices.references.map (some ∘ Reference.wireKey) := by
  simp only [options]
  split <;> simp [Function.comp_def]

theorem SearchChoices.of_keys
  {Key Details : Type}
  [ToJson Key]
  (results : LookupResults Key Details)
  : (SearchChoices.of results).options.options.map SelectOption.key
      = results.found.map (some ∘ LookupCandidate.wireKey) := by
  rw [options_keys]
  simp [SearchChoices.of, Function.comp_def, LookupCandidate.wireKey]
