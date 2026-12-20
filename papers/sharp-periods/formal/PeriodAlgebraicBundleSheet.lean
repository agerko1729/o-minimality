module

public import PeriodAlgebraicBundleSheet.Pull
public import PeriodAlgebraicBundleSheet.Analytic

@[expose] public section

/-! # Complex points and analytic charts for smooth affine sheets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open AlgebraicBundleLine
open scoped AffineRings
def Claims : Prop :=
  (∀ (R I : Type) [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R I),
    IsLocalHomeomorph (coords X) ∧ (∀ x, Nonempty (Local X x)) ∧
    ∀ (U : Set (Pt R)) (ho : IsOpen U) i a,
      ((region X ho).field i).op (algebraic X ho a) = algebraic X ho ((X.frame.frame i).op a)) ∧
  ∀ (R I : Type) [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R (Option I)) (E : Emb R) (a : ℂ),
    Nonempty (Tube.Chart (tubeMap X a)) ∧ Bijective (center X E a).h ∧ Bijective (puncture X E a).h

theorem verified : Claims := by
  constructor
  · intro _ _ _ _ _ X
    exact ⟨local_homeo X,inverse X,fun _ ho => derivative X ho⟩
  intro _ _ _ _ _ X E a
  exact ⟨tube X a,center_bijective X E a,puncture_bijective X E a⟩

end SharpPeriods.AlgebraicBundleSheet
