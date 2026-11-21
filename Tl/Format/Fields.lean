import Tl.Format.Ids

namespace Tl.Format

/-- The case-insensitive discriminator shared by resolution and slug validation. -/
def isIdToken (token : String) : Bool := token.toLower.startsWith idAffix

theorem displayId_isIdToken (bare : String) : isIdToken (displayId bare) = true := by
  apply String.startsWith_string_iff.mpr
  simp only [displayId, String.toLower, String.toList_map, String.toList_append, List.map_append]
  exact ⟨bare.toList.map Char.toLower, rfl⟩

/-- A title at a local write boundary. Log decoding still accepts older titles. -/
def titleHasText (s : String) : Bool :=
  s.toList.any fun c =>
    let n := c.toNat
    !(c.isWhitespace || n == 0x0B || n == 0x0C || n == 0x85 || n == 0xA0 ||
      n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 ||
      n == 0x202F || n == 0x205F || n == 0x3000)

structure Title where
  value : String
  hasText : titleHasText value = true

def Title.parse? (s : String) : Option Title :=
  if h : titleHasText s = true then some ⟨s, h⟩ else none

def Title.hint : String := "give a title containing at least one non-whitespace character"

/-- Hyphen-separated, nonempty ASCII alphanumeric parts. Case and the
    reserved id affix are checked separately by the slug constructor. -/
def slugPartsValid (s : String) : Bool :=
  (s.splitOn "-").all fun part => !part.isEmpty && part.toList.all Char.isAlphanum

structure Slug where
  value : String
  canonical : value.toLower = value
  bare : isIdToken value = false
  validParts : slugPartsValid value = true

def Slug.parse? (s : String) : Option Slug :=
  if h : s.toLower = s ∧ isIdToken s = false ∧ slugPartsValid s = true then
    let ⟨canonical, bare, validParts⟩ := h
    some ⟨s, canonical, bare, validParts⟩
  else none

def Slug.hint : String :=
  "give a slug matching [a-z0-9]+(-[a-z0-9]+)* without the reserved 'tl-' prefix"

theorem Slug.ne_displayId (slug : Slug) (bare : String) : slug.value ≠ displayId bare := by
  intro h
  have hid : isIdToken slug.value = true := h ▸ displayId_isIdToken bare
  rw [slug.bare] at hid
  cases hid

end Tl.Format
