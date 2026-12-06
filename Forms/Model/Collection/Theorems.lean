module

public import Forms.Model.Collection

public section
namespace Forms.Model.Collection

variable {β : Type}

theorem id_of_find?
  {id : Uuid}
  {collection : Collection β}
  {item : Item β}
  (found : collection.find? id = some item)
  : item.id = id := by
  simpa using List.find?_some found

theorem find?_setValue
  {id : Uuid}
  {collection : Collection β}
  {item : Item β}
  (value : β)
  (found : collection.find? id = some item)
  : (collection.setValue id value).find? id = some { id, value } := by
  have same := id_of_find? found
  simp only [find?, setValue, mapEntries, List.find?_map, Function.comp_def, id_setValueIf]
    at found ⊢
  simp [found, setValueIf, same]

theorem setValueIf_setValueIf
  (id : Uuid)
  (first second : β)
  (item : Item β)
  : setValueIf id second (setValueIf id first item) = setValueIf id second item := by
  unfold setValueIf
  split <;> simp_all

theorem setValue_setValue
  (id : Uuid)
  (first second : β)
  (collection : Collection β)
  : (collection.setValue id first).setValue id second = collection.setValue id second := by
  ext1
  simp [setValue, mapEntries, Function.comp_def, setValueIf_setValueIf]

theorem ids_setValue
  (id : Uuid)
  (value : β)
  (collection : Collection β)
  : (collection.setValue id value).ids = collection.ids := by
  simp [ids, setValue, mapEntries, Function.comp_def, id_setValueIf]

theorem erase_setValue
  (id : Uuid)
  (value : β)
  (collection : Collection β)
  : (collection.setValue id value).erase id = collection.erase id := by
  ext1
  simp only [erase, setValue, mapEntries, List.filter_map, Function.comp_def, id_setValueIf]
  refine (List.map_congr_left fun item kept => ?_).trans (List.map_id _)
  simp_all [setValueIf]

theorem erase_append
  (id : Uuid)
  (value : β)
  (collection : Collection β)
  (fresh : id ∉ collection.ids)
  : (collection.append id value fresh).erase id = collection := by
  ext1
  simp only [ids, List.mem_map, not_exists, not_and] at fresh
  simpa [erase, append, List.filter_eq_self] using fresh

theorem find?_append
  (id : Uuid)
  (value : β)
  (collection : Collection β)
  (fresh : id ∉ collection.ids)
  : (collection.append id value fresh).find? id = some { id, value } := by
  simp only [ids, List.mem_map, not_exists, not_and] at fresh
  have absent : collection.entries.find? (·.id == id) = none :=
    List.find?_eq_none.mpr (by simpa using fresh)
  simp [find?, append, List.find?_append, absent]

end Forms.Model.Collection
