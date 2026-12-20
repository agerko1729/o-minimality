module

public import PeriodTensorConnection.Flat
public import PeriodApparentLattice.Restriction
public import PeriodAlgebraicBundleFree.Stalks
public import PeriodAlgebraicBundleFree.Generators
public import PeriodAffineArithmetic.Coframe
public import Mathlib.RingTheory.LocalProperties.Projective

@[expose] public section

/-!
# Finite differential modules over a smooth coframed algebra are projective
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open AlgebraicBundleFree
variable {A M : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M]
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)

include F in
theorem stable (d : Fin n → Derivation ℂ A A) (m : ℕ) (v : Fin m → M) : Stable d v := by
  intro a h k
  use fun i => F.apply (d k) (v i)
  simp only [← F.leibniz,← map_sum,show ∑ i, a i • v i = 0 from h, map_zero]

variable [Algebra.Smooth ℂ A] [Module.Finite A M]

include D F in
theorem locally_free (I : Ideal A) [I.IsMaximal] :
    Module.Free (Localization.AtPrime I) (Localization.AtPrime I ⊗[A] M) := by
  let B := Localization.AtPrime I
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization I.primeCompl
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing I.primeCompl B
    (Algebra.FiniteType.isNoetherianRing ℂ A)
  obtain ⟨p,hp⟩ := complex_quotient I
  let u := Variation.Coordinates.centered D.x p
  have hc : Variation.Coordinates u D.component := (AffineArithmetic.coordinates D).center p
  let t := algebraMap A B ∘ u
  let d i := ApparentLattice.prolong A B (D.component i)
  have ht : Ideal.span (range t) = IsLocalRing.maximalIdeal B :=
    parameters p I hp.symm hc (Variation.Coordinates.vanishes p)
  have hd (i j) : d i (t j) = if i = j then 1 else 0 := by
    simp only [d,t,Function.comp_apply,ApparentLattice.prolong_eq,hc.dual]
    split <;> simp_all
  exact free d t ht hd (stable (flat D F) d)

include D F in
theorem projective : Module.Projective A M := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have := Module.finitePresentation_of_finite A M
  have (P : Ideal A) [P.IsMaximal] : IsLocalizedModule P.primeCompl (inc A (Localization.AtPrime P) M) :=
    (isLocalizedModule_iff_isBaseChange _ (Localization.AtPrime P) _).2
      (IsBaseChange.of_equiv (LinearEquiv.refl _ _) fun _ => rfl)
  refine Module.projective_of_localization_maximal' (fun P _ => Localization.AtPrime P)
    (fun P _ => Localization.AtPrime P ⊗[A] M) (fun P _ => inc A (Localization.AtPrime P) M) ?_
  intro I h
  have := locally_free D F I
  infer_instance

end SharpPeriods.TensorConnection
