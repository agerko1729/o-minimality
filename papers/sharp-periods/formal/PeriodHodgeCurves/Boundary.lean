module

public import PeriodHodgeCurves.Line

@[expose] public section

/-!
# Extension only at the missing points of étale coordinate lines
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open RationalFunctions HodgeCoordinates
variable {n : ℕ} {H : Poly n} {f : V n → ℂ}

def Boundary (H : Poly n) (f : V n → ℂ) :=
  ∀ a b,slice H a b ≠ 0 →
    (∀ z,RationalFunctions.line a b z ∉ principal H → MeromorphicAt (f ∘ RationalFunctions.line a b) z) ∧
    MeromorphicAt (fun z : ℂ => f (RationalFunctions.line a b z⁻¹)) 0

theorem necessary (hd : Converse.Def Boxes.Leaves (Graph (principal H) f)) (ha : OnCurves H f) :
    Boundary H f := by
  intro a b h
  let s := (slice H a b).roots.toFinset
  have hs t : t ∉ s ↔ RationalFunctions.line a b t ∈ principal H := by
    rw [show t ∉ s ↔ ¬ (slice H a b).IsRoot t by simp [s,Polynomial.mem_roots h]]
    exact not_congr (by rw [Polynomial.IsRoot,slice_eval])
  have he := HodgeCoordinates.line (graph_line hd a b s hs) (fun t ht => ha a b t ((hs t).mp ht))
  have hv := extension.mp he
  exact ⟨fun z _ => hv.1 z,hv.2⟩

theorem fraction (hh : H ≠ 0) (ha : OnCurves H f) (h : Boundary H f) : Fraction f := by
  let g := fun z => MvPolynomial.eval z H * f z
  have hl : OnLines univ g := by
    intro a b
    by_cases e : slice H a b = 0
    · exact ⟨0,1,one_ne_zero,fun z _ => by simp [g,← slice_eval,e]⟩
    obtain ⟨u,v⟩ := h a b e
    have t (z) : MeromorphicAt (f ∘ RationalFunctions.line a b) z :=
      if he : RationalFunctions.line a b z ∈ principal H then ha a b z he else u z he
    obtain ⟨p,q,hq,he⟩ := rational ⟨t,v⟩
    refine ⟨slice H a b * p,q,hq,fun z _ => ?_⟩
    rw [Polynomial.eval_mul,slice_eval,← he]
    exact mul_left_comm _ _ _
  obtain ⟨p,q,hq,he⟩ := separate n g hl
  refine ⟨p,q * H,mul_ne_zero hq hh,?_⟩
  filter_upwards [he] with z hz
  rw [map_mul,mul_assoc]
  exact hz

end SharpPeriods.HodgeCurves
