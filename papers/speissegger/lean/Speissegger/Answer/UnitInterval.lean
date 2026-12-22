module

public import Speissegger.QuestionCells
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # A common real coordinate for variable open intervals -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


namespace Interval

abbrev U := Ioo (-1:ℝ) 1
def iso := orderIsoIooNegOneOne ℝ
def encode (x : ℝ) : ℝ := (iso x).val
def decode (y : ℝ) : ℝ := if h : y ∈ U then iso.symm ⟨y,h⟩ else 0

theorem in_U (x : ℝ) : encode x ∈ U := (iso x).property

theorem encoded_lt (x y : ℝ) : encode x < encode y ↔ x < y := iso.lt_iff_lt

theorem undo (x : ℝ) : decode (encode x) = x := by
  rw [decode,dite_eq_left (in_U x)]
  exact iso.symm_apply_apply x

theorem redo {y : ℝ} (h : y ∈ U) : encode (decode y) = y := by
  rw [decode,dite_eq_left h]
  exact congrArg Subtype.val (iso.apply_symm_apply ⟨y,h⟩)

theorem continuous_encode : Continuous encode := continuous_subtype_val.comp iso.continuous

theorem continuous_decode : ContinuousOn decode U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : U.domRestrict decode = iso.symm := by
    funext y
    change decode y.val = _
    rw [decode,dite_eq_left y.property]
  rw [he]
  exact iso.symm.continuous

def lo (a : Option ℝ) := a.elim (-1:ℝ) encode
def hi (b : Option ℝ) := b.elim (1:ℝ) encode

def Good (l u : ℝ) : Prop := -1 ≤ l ∧ l < u ∧ u ≤ 1

theorem bounds (a b : Option ℝ) (y : ℝ) :
    y ∈ times a b ↔ encode y ∈ Ioo (lo a) (hi b) := by
  have h₁ : y ∈ a.elim univ Ioi ↔ lo a < encode y := by
    cases a
    · exact ⟨fun _ => (in_U y).1,fun _ => mem_univ _⟩
    exact (encoded_lt _ _).symm
  have h₂ : y ∈ b.elim univ Iio ↔ encode y < hi b := by
    cases b
    · exact ⟨fun _ => (in_U y).2,fun _ => mem_univ _⟩
    exact (encoded_lt _ _).symm
  exact and_congr h₁ h₂

theorem good {a b : Option ℝ} (h : (times a b).Nonempty) : Good (lo a) (hi b) := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨hl,hr⟩ := (bounds a b y).mp hy
  refine ⟨?_,hl.trans hr,?_⟩
  · cases a
    · exact le_rfl
    exact (in_U _).1.le
  cases b
  · exact le_rfl
  exact (in_U _).2.le

def fit (l u t : ℝ) := (l+u+(u-l)*t)/2
def stretch (l u y : ℝ) := (2*y-l-u)/(u-l)

variable {l u t y : ℝ}

theorem Good.sub (h : Good l u) : Ioo l u ⊆ U :=
  fun _ hy => ⟨h.1.trans_lt hy.1,hy.2.trans_le h.2.2⟩

theorem Good.fit (h : Good l u) (ht : t ∈ U) : fit l u t ∈ Ioo l u := by
  have hh := sub_pos.mpr h.2.1
  change -1 < t ∧ t < 1 at ht
  constructor <;> unfold Interval.fit <;>
    linarith [mul_lt_mul_of_pos_left ht.1 hh,mul_lt_mul_of_pos_left ht.2 hh]

theorem Good.stretch (h : Good l u) (hy : y ∈ Ioo l u) : stretch l u y ∈ U := by
  have hh := sub_pos.mpr h.2.1
  exact ⟨(lt_div_iff₀ hh).mpr (by linarith [hy.1]),(div_lt_iff₀ hh).mpr (by linarith [hy.2])⟩

def put (l u t : ℝ) := decode (fit l u (encode t))
def get (l u y : ℝ) := decode (stretch l u (encode y))

theorem Good.put (h : Good l u) (t : ℝ) : encode (put l u t) ∈ Ioo l u := by
  have ht := h.fit (in_U t)
  rw [Interval.put,redo (h.sub ht)]
  exact ht

theorem Good.get_put (h : Good l u) (t : ℝ) : get l u (Interval.put l u t) = t := by
  have hh : u-l ≠ 0 := (sub_pos.mpr h.2.1).ne'
  have he : Interval.stretch l u (Interval.fit l u (encode t)) = encode t := by
    unfold Interval.stretch Interval.fit
    field_simp
    ring
  rw [get,Interval.put,redo (h.sub (h.fit (in_U t))),he,undo]

theorem Good.put_get (h : Good l u) (hy : encode y ∈ Ioo l u) :
    Interval.put l u (get l u y) = y := by
  have hh : u-l ≠ 0 := (sub_pos.mpr h.2.1).ne'
  have he : Interval.fit l u (Interval.stretch l u (encode y)) = encode y := by
    unfold Interval.fit Interval.stretch
    field_simp
    ring
  rw [Interval.put,get,redo (h.stretch hy),he,undo]

end Interval
end Speissegger.Question
