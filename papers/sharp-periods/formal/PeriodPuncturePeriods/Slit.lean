module

public import PeriodPuncturePeriods.Circle

@[expose] public section

/-!
# The two slit neighborhoods and their intersection
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


abbrev Coord := ℂ →L[ℝ] ℝ
def slit (p : ℂ) (f : Coord) : Set ℂ := {z | z.re≠p.re ∨ f p<f z}

theorem slit_open (p : ℂ) (f : Coord) : IsOpen (slit p f) :=
  (isOpen_ne_fun Complex.continuous_re continuous_const).union (isOpen_lt continuous_const f.continuous)

theorem slit_star {p x : ℂ} (f : Coord) (e : x.re=p.re) (u : f p<f x) :
    StarConvex ℝ x (slit p f) := by
  intro y hy s t hs ht h
  rcases hy with v | v
  · by_cases q : t=0
    · rw [q,add_zero] at h
      rw [q,h,zero_smul,add_zero,one_smul]
      exact .inr u
    left
    intro eq
    have b : t*(y.re-p.re)=0 := by
      change (Complex.reCLM (s • x+t • y))=p.re at eq
      rw [map_add,map_smul,map_smul] at eq
      change s*x.re+t*y.re=p.re at eq
      rw [e] at eq
      linear_combination eq - p.re*h
    exact v (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left q))
  right
  exact (convex_halfSpace_gt f.toLinearMap.isLinear (f p)) u v hs ht h

abbrev up (p : ℂ) := slit p Complex.imCLM
abbrev down (p : ℂ) := slit p (-Complex.imCLM)

theorem up_iff (p z : ℂ) : z∈up p ↔ z.re≠p.re ∨ p.im<z.im := Iff.rfl
theorem down_iff (p z : ℂ) : z∈down p ↔ z.re≠p.re ∨ z.im<p.im :=
  or_congr_right neg_lt_neg_iff

theorem slit_union (p : ℂ) : up p∪down p={p}ᶜ := by
  ext x
  rw [mem_union,up_iff,down_iff,mem_compl_iff,mem_singleton_iff,Complex.ext_iff]
  grind

theorem overlap (p : ℂ) : up p∩down p={x | x.re≠p.re} := by
  ext x
  rw [mem_inter_iff,up_iff,down_iff,mem_ofPred_eq]
  grind


end SharpPeriods.PuncturePeriods
