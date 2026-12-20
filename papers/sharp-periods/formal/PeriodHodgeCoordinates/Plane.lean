module

public import PeriodHodgeCoordinates.Lines
public import PeriodHodgeCoordinates.Poles

@[expose] public section

/-!
# Simultaneous generic polynomial denominators for line-meromorphic scalars
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions
variable {n : ℕ}

variable {H : Poly n} {f : V n → ℂ}

def OnCurves (H : Poly n) (f : V n → ℂ) : Prop :=
  ∀ a b z,RationalFunctions.line a b z ∈ principal H → MeromorphicAt (f ∘ RationalFunctions.line a b) z

theorem fractions (hh : H ≠ 0) (hd : Converse.Def Boxes.Leaves (Graph (principal H) f))
    (ha : OnCurves H f) : Fraction f := by
  let g := fun y => if y ∈ principal H then f y else 0
  have hl : OnLines univ g := by
    intro a b
    by_cases h : slice H a b = 0
    · refine ⟨0,1,one_ne_zero,fun t _ => ?_⟩
      have hx : RationalFunctions.line a b t ∉ principal H := by
        intro ht
        apply ht
        rw [← slice_eval,h,Polynomial.eval_zero]
      simp [g,hx]
    let s := (slice H a b).roots.toFinset
    have hs t : t ∉ s ↔ RationalFunctions.line a b t ∈ principal H := by
      rw [show t ∉ s ↔ ¬ (slice H a b).IsRoot t by simp [s,Polynomial.mem_roots h]]
      exact not_congr (by rw [Polynomial.IsRoot,slice_eval])
    obtain ⟨p,q,hq,he⟩ := HodgeCoordinates.line (graph_line hd a b s hs)
      (fun t ht => ha a b t ((hs t).mp ht))
    refine ⟨slice H a b * p,slice H a b * q,mul_ne_zero h hq,fun t _ => ?_⟩
    rw [Polynomial.eval_mul,Polynomial.eval_mul,mul_assoc]
    by_cases ht : RationalFunctions.line a b t ∈ principal H
    · rw [show g _ = _ from ite_eq_left ht]
      exact congrArg _ (he t)
    rw [slice_eval,not_ne_iff.mp ht,zero_mul,zero_mul]
  obtain ⟨p,q,hq,he⟩ := separate _ g hl
  refine ⟨p,q,hq,?_⟩
  filter_upwards [he,principal_eval _ _ hh] with x hx hy
  rwa [show g x = f x from ite_eq_left hy] at hx

end SharpPeriods.HodgeCoordinates
