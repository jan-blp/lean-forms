module

public import Forms.Model.SearchSelect
public import Forms.Runtime.Display

public section
namespace Tests.Combobox
open Lean Forms.Model Forms.Runtime

structure Found where
  search : Display.ControlOf Display.TextInput
  choice : Display.ControlOf Display.ChoiceInput
  picked : Option String
  note : List Display.View

mutual
def comboboxes : Display.View → List Found
  | .combobox search choice picked note => { search, choice, picked, note } :: comboboxesAll note
  | .stack (children := children) .. => comboboxesAll children
  | .list (children := children) .. => comboboxesAll children
  | .table (rows := rows) (footer := footer) .. => comboboxesRows rows ++ comboboxes footer
  | .keyed _ body => comboboxes body
  | .control _ => []
  | .computed .. => []
  | .marker _ => []
  | .hidden => []

def comboboxesAll : List Display.View → List Found
  | [] => []
  | view :: rest => comboboxes view ++ comboboxesAll rest

def comboboxesRows : List Display.TableRow → List Found
  | [] => []
  | { cells, .. } :: rest => comboboxesAll cells ++ comboboxesRows rest
end

def find (view : Display.View) (label : String) : IO Found := do
  let some found := (comboboxes view).find? (·.choice.label == label)
    | throw (IO.userError s!"FAIL no combobox {label}")
  return found

def Found.options (found : Found) : List String :=
  found.choice.input.options.map (·.label)

def Found.notes (found : Found) : List String :=
  found.note.filterMap fun
    | .computed _ text => some text
    | .control _
    | .stack ..
    | .marker _
    | .list ..
    | .table ..
    | .keyed ..
    | .combobox ..
    | .hidden => none

def wire {Key : Type} [ToJson Key] (reference : Reference Key) : String :=
  Forms.Model.Key.encode (some reference.wireKey)

end Tests.Combobox
