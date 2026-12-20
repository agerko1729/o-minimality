module

public import PeriodAlgebraicBundleCurve.Nilpotent
public import PeriodAlgebraicBundleCurve.Excision

@[expose] public section

/-! # The generic ordinary differential equation for an affine slice -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open AlgebraicBundleLine
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R (Option I))

theorem exists_family (s : Finset ℂ) :
    ∃ (p : Polynomial ℂ) (B : Family (X.away (Forms.poly X.frame p))), B.p = p ∧ s ⊆ B.poles := by
  obtain ⟨F⟩ := X.framed
  let p := F.p * CurveComparison.punctures s
  have hp : p ≠ 0 := mul_ne_zero F.nz
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _))
  let B := localized X F p hp (dvd_mul_right _ _)
  refine ⟨p,B,rfl,fun z hz => ?_⟩
  by_contra hn
  have hu : p.eval z ≠ 0 := (B.iff _).mp hn
  have he := (CurveComparison.punctures_ne (s := s) z).not.mpr (not_not.mpr hz)
  exact hu (by unfold p; rw [Polynomial.eval_mul,not_ne_iff.mp he,mul_zero])

def Claims : Prop :=
  ∀ (R I : Type) [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R (Option I)) (s : Finset ℂ),
    ∃ (p : Polynomial ℂ) (B : Family (X.away (Forms.poly X.frame p))),
      B.p = p ∧ s ⊆ B.poles ∧ Bijective B.value ∧ CurveComparison.Nilpotent B.poles B.A ∧
      (∀ v, (X.away (Forms.poly X.frame p)).complex.op.d 0 (B.value v) = B.value (B.nabla v)) ∧
      (∀ v, CurveComparison.Solves B.A B.good (B.eval (B.nabla v)) (B.eval v)) ∧
      (∀ y, CurveComparison.Rational B.poles y → ∃ v, EqOn (B.eval v) y B.good)

theorem verified : Claims := by
  intro R I _ _ _ X s
  obtain ⟨p,B,h,h'⟩ := exists_family X s
  exact ⟨p,B,h,h',B.bijective,B.nilpotent,B.connection,B.solves,B.realize⟩

end SharpPeriods.AlgebraicBundleCurve
