module

public import Forms.Runtime.Display

public section
namespace Forms.Runtime.Display

mutual
theorem View.dedupeFrom_spec
  (seen : List ControlKey)
  (view : View)
  (nodup : seen.Nodup)
  : (view.dedupeFrom seen).seen =
      ((view.dedupeFrom seen).deduped.controls.map (·.key)).reverse ++ seen ∧
    (view.dedupeFrom seen).seen.Nodup := by
  match view with
  | .control c =>
    by_cases h : c.key ∈ seen
    · simp [View.dedupeFrom, h, View.controls, nodup]
    · simp [View.dedupeFrom, h, View.controls, nodup]
  | .stack label hint children =>
    have := View.dedupeAll_spec seen children nodup
    simpa [View.dedupeFrom, View.controls] using this
  | .list label children messages =>
    have := View.dedupeAll_spec seen children nodup
    simpa [View.dedupeFrom, View.controls] using this
  | .table label headers rows footer messages =>
    have ⟨row_keys, row_nodup⟩ := View.dedupeRows_spec seen rows nodup
    have ⟨footer_keys, footer_nodup⟩ := View.dedupeFrom_spec (View.dedupeRows seen rows).seen footer row_nodup
    refine ⟨?_, ?_⟩
    · simp only [View.dedupeFrom, View.controls]
      rw [footer_keys, row_keys]
      simp
    · simpa [View.dedupeFrom] using footer_nodup
  | .keyed key body =>
    have := View.dedupeFrom_spec seen body nodup
    simpa [View.dedupeFrom, View.controls] using this
  | .combobox search choice picked note =>
    by_cases h : search.key ∈ seen ∨ choice.key ∈ seen ∨ search.key = choice.key
    · simp [View.dedupeFrom, h, View.controls, nodup]
    · have fresh : (choice.key :: search.key :: seen).Nodup := by
        simp only [not_or] at h
        simp [h.1, h.2.1, Ne.symm h.2.2, nodup]
      have ⟨note_keys, note_nodup⟩ := View.dedupeAll_spec _ note fresh
      refine ⟨?_, ?_⟩
      · simp only [View.dedupeFrom, h, ite_false, View.controls]
        rw [note_keys]
        simp [ControlOf.erase]
      · simpa [View.dedupeFrom, h] using note_nodup
  | .hidden => simp [View.dedupeFrom, View.controls, nodup]
  | .computed .. => simp [View.dedupeFrom, View.controls, nodup]
  | .marker _ => simp [View.dedupeFrom, View.controls, nodup]

theorem View.dedupeAll_spec
  (seen : List ControlKey)
  (views : List View)
  (nodup : seen.Nodup)
  : (View.dedupeAll seen views).seen =
      ((View.controlsAll (View.dedupeAll seen views).deduped).map (·.key)).reverse ++ seen ∧
    (View.dedupeAll seen views).seen.Nodup := by
  match views with
  | [] => simp [View.dedupeAll, View.controlsAll, nodup]
  | view :: rest =>
    have ⟨head_keys, head_nodup⟩ := View.dedupeFrom_spec seen view nodup
    have ⟨tail_keys, tail_nodup⟩ := View.dedupeAll_spec (view.dedupeFrom seen).seen rest head_nodup
    refine ⟨?_, ?_⟩
    · simp only [View.dedupeAll, View.controlsAll]
      rw [tail_keys, head_keys]
      simp
    · simpa [View.dedupeAll] using tail_nodup

theorem View.dedupeRows_spec
  (seen : List ControlKey)
  (rows : List TableRow)
  (nodup : seen.Nodup)
  : (View.dedupeRows seen rows).seen =
      ((View.controlsRows (View.dedupeRows seen rows).deduped).map (·.key)).reverse ++ seen ∧
    (View.dedupeRows seen rows).seen.Nodup := by
  match rows with
  | [] => simp [View.dedupeRows, View.controlsRows, nodup]
  | ⟨key, label, cells, selected⟩ :: rest =>
    have ⟨head_keys, head_nodup⟩ := View.dedupeAll_spec seen cells nodup
    have ⟨tail_keys, tail_nodup⟩ := View.dedupeRows_spec (View.dedupeAll seen cells).seen rest head_nodup
    refine ⟨?_, ?_⟩
    · simp only [View.dedupeRows, View.controlsRows]
      rw [tail_keys, head_keys]
      simp
    · simpa [View.dedupeRows] using tail_nodup
end

theorem View.dedupe_keys_nodup (view : View) : (view.dedupe.controls.map (·.key)).Nodup := by
  have ⟨seen_keys, nodup⟩ := View.dedupeFrom_spec [] view List.nodup_nil
  have keys : ((view.dedupeFrom []).deduped.controls.map (·.key)).reverse.Nodup := by
    rw [seen_keys, List.append_nil] at nodup
    exact nodup
  unfold List.Nodup at keys
  exact (List.pairwise_reverse.mp keys).imp Ne.symm

end Forms.Runtime.Display
