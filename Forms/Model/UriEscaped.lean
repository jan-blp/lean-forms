module

public import Forms.Model.Scalar

@[expose] public section
namespace Forms.Model

/-- RFC 3986 unreserved characters, which never need percent-encoding. -/
def Uri.isUnreserved (char : Char) : Bool :=
  char.isAlphanum || char == '-' || char == '.' || char == '_' || char == '~'

def Uri.isHexDigit (char : Char) : Bool :=
  char.isDigit || "ABCDEFabcdef".toList.contains char

/-- Unreserved characters and `%` followed by two hexadecimal digits. -/
def Uri.isEscaped : List Char → Bool
  | [] => true
  | char :: rest =>
    if char = '%' then
      match rest with
      | high :: low :: rest => Uri.isHexDigit high && Uri.isHexDigit low && Uri.isEscaped rest
      | [_] => false
      | [] => false
    else
      Uri.isUnreserved char && Uri.isEscaped rest

theorem Uri.isEscaped_of_unreserved
  (characters : List Char)
  (unreserved : characters.all Uri.isUnreserved)
  : Uri.isEscaped characters := by
  induction characters with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at unreserved
    have notPercent : head ≠ '%' := by
      rintro rfl
      exact absurd unreserved.1 (by decide)
    unfold Uri.isEscaped
    simp [notPercent, unreserved.1, ih unreserved.2]

def Uri.hexDigit (digit : Fin 16) : Char :=
  "0123456789ABCDEF".toList.getD digit '0'

theorem Uri.isHexDigit_hexDigit : ∀ digit : Fin 16, Uri.isHexDigit (Uri.hexDigit digit) := by
  decide

/-- Percent-encodes a UTF-8 byte unless it is an unreserved character. -/
def Uri.encodeByte (byte : UInt8) : List Char :=
  let char := Char.ofNat byte.toNat
  if Uri.isUnreserved char then
    [char]
  else
    have := byte.toNat_lt
    ['%', Uri.hexDigit ⟨byte.toNat / 16, by omega⟩, Uri.hexDigit ⟨byte.toNat % 16, by omega⟩]

def Uri.encode (text : String) : List Char :=
  text.toUTF8.data.toList.flatMap Uri.encodeByte

theorem Uri.isEscaped_encodeByte_append
  (byte : UInt8)
  (rest : List Char)
  (escaped : Uri.isEscaped rest)
  : Uri.isEscaped (Uri.encodeByte byte ++ rest) := by
  unfold Uri.encodeByte
  dsimp only
  split
  · next unreserved =>
    have notPercent : Char.ofNat byte.toNat ≠ '%' := by
      intro same
      rw [same] at unreserved
      exact absurd unreserved (by decide)
    rw [List.singleton_append]
    unfold Uri.isEscaped
    simp [notPercent, unreserved, escaped]
  · simp only [List.cons_append, List.nil_append]
    unfold Uri.isEscaped
    simp [Uri.isHexDigit_hexDigit, escaped]

theorem Uri.isEscaped_encode (text : String) : Uri.isEscaped (Uri.encode text) := by
  unfold Uri.encode
  generalize text.toUTF8.data.toList = bytes
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    rw [List.flatMap_cons]
    exact Uri.isEscaped_encodeByte_append byte _ ih

structure UriEscaped where
  value : String
  valid : Uri.isEscaped value.toList := by decide +kernel
  deriving DecidableEq

instance : Hashable UriEscaped where
  hash escaped := hash escaped.value

instance : Repr UriEscaped where
  reprPrec escaped _ := repr escaped.value

def UriEscaped.ofList? (characters : List Char) : Option UriEscaped :=
  if valid : Uri.isEscaped characters then
    some { value := String.ofList characters, valid := by rw [String.toList_ofList]; exact valid }
  else
    none

def UriEscaped.ofString? (text : String) : Option UriEscaped :=
  UriEscaped.ofList? text.toList

class ToUriEscaped (α : Type) where
  toUriEscaped : α → UriEscaped

export ToUriEscaped (toUriEscaped)

instance : ToUriEscaped UriEscaped where
  toUriEscaped escaped := escaped

instance : ToUriEscaped String where
  toUriEscaped text := {
    value := String.ofList (Uri.encode text)
    valid := by
      rw [String.toList_ofList]
      exact Uri.isEscaped_encode text }

theorem Uuid.canonicalFrom_unreserved
  (characters : List Char)
  (position : Nat)
  (canonical : Uuid.canonicalFrom characters position)
  : characters.all Uri.isUnreserved := by
  induction characters generalizing position with
  | nil => rfl
  | cons head tail ih =>
    simp only [Uuid.canonicalFrom, Bool.and_eq_true] at canonical
    have hexUnreserved : ∀ c ∈ Uuid.hexDigits, Uri.isUnreserved c := by decide
    have headUnreserved : Uri.isUnreserved head := by
      split at canonical
      · simp only [beq_iff_eq] at canonical
        rw [canonical.1]
        decide
      · exact hexUnreserved head (by simpa using canonical.1)
    simp [headUnreserved, ih (position + 1) canonical.2]

instance : ToUriEscaped Uuid where
  toUriEscaped uuid := {
    value := uuid.value
    valid := Uri.isEscaped_of_unreserved _
      (Uuid.canonicalFrom_unreserved uuid.value.toList 0 uuid.canonical) }

theorem Nat.toDigits_unreserved (n : Nat) : (Nat.toDigits 10 n).all Uri.isUnreserved :=
  List.all_eq_true.mpr fun _ digit => by
    have := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) digit
    simp [Uri.isUnreserved, Char.isAlphanum, this]

instance : ToUriEscaped Nat where
  toUriEscaped n := {
    value := String.ofList (Nat.toDigits 10 n)
    valid := by
      rw [String.toList_ofList]
      exact Uri.isEscaped_of_unreserved _ (Nat.toDigits_unreserved n) }

/-- Splits at each `separator`, keeping empty parts; `part` holds the current one reversed. -/
def Uri.splitFrom (separator : Char) (part : List Char) : List Char → List (List Char)
  | [] => [part.reverse]
  | char :: rest =>
    if char = separator then part.reverse :: Uri.splitFrom separator [] rest
    else Uri.splitFrom separator (char :: part) rest

/-- The characters before the first `separator`, and those after it if there is one. -/
def Uri.splitFirst (separator : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | char :: rest =>
    if char = separator then ([], some rest)
    else
      let (before, after) := Uri.splitFirst separator rest
      (char :: before, after)

def Uri.escapedParts? : List (List Char) → Option (List UriEscaped)
  | [] => some []
  | part :: rest =>
    match UriEscaped.ofList? part, Uri.escapedParts? rest with
    | some escaped, some others => some (escaped :: others)
    | some _, none => none
    | none, some _ => none
    | none, none => none

structure UriQueryParameter where
  key : UriEscaped
  value : UriEscaped
  deriving DecidableEq, Hashable, Repr

def UriQueryParameter.ofList? (characters : List Char) : Option UriQueryParameter :=
  match Uri.splitFirst '=' characters with
  | (_, none) => none
  | (key, some value) =>
    match UriEscaped.ofList? key, UriEscaped.ofList? value with
    | some key, some value => some { key, value }
    | some _, none => none
    | none, some _ => none
    | none, none => none

def UriQueryParameter.parameters? : List (List Char) → Option (List UriQueryParameter)
  | [] => some []
  | parameter :: rest =>
    match UriQueryParameter.ofList? parameter, UriQueryParameter.parameters? rest with
    | some parameter, some others => some (parameter :: others)
    | some _, none => none
    | none, some _ => none
    | none, none => none

/-- `/`-separated escaped segments followed by `&`-separated query parameters, if any. -/
structure UriEscapedPath where
  segments : List UriEscaped
  query : List UriQueryParameter
  deriving DecidableEq, Hashable, Repr

instance : ToString UriEscapedPath where
  toString path :=
    let segments := String.join (path.segments.map fun segment => "/" ++ segment.value)
    let parameters := path.query.map fun parameter => parameter.key.value ++ "=" ++ parameter.value.value
    if parameters.isEmpty then segments else segments ++ "?" ++ "&".intercalate parameters

def UriEscapedPath.segments? : List Char → Option (List UriEscaped)
  | [] => some []
  | '/' :: rest => Uri.escapedParts? (Uri.splitFrom '/' [] rest)
  | _ :: _ => none

def UriEscapedPath.ofString? (text : String) : Option UriEscapedPath :=
  match Uri.splitFirst '?' text.toList with
  | (path, none) =>
    match UriEscapedPath.segments? path with
    | some segments => some { segments, query := [] }
    | none => none
  | (_, some []) => none
  | (path, some (head :: tail)) =>
    match UriEscapedPath.segments? path,
      UriQueryParameter.parameters? (Uri.splitFrom '&' [] (head :: tail)) with
    | some segments, some query => some { segments, query }
    | some _, none => none
    | none, some _ => none
    | none, none => none

def UriEscapedPath.ofLiteral
  (text : String)
  (valid : (UriEscapedPath.ofString? text).isSome := by decide +kernel)
  : UriEscapedPath :=
  (UriEscapedPath.ofString? text).get valid

instance : Lean.ToJson UriEscapedPath where
  toJson path := Lean.toJson (toString path)

instance : Lean.FromJson UriEscapedPath where
  fromJson? json := do
    let text ← json.getStr?
    match UriEscapedPath.ofString? text with
    | some path => .ok path
    | none => .error s!"Invalid URI path: {text}"

end Forms.Model
