module

public import PeriodAlgebraicBundleStokes.Naturality
public import PeriodAlgebraicBundleSheet

@[expose] public section

/-! # Integration on a smooth complex affine sheet -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleLine AlgebraicBundleSheet AlgebraicBundleForms SharpLN.LN Cycles.Chains Filter
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
def Claims : Prop :=
  ∀ (R I : Type) [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R I) (E : Emb R) (U : Set (Pt R)),
    (∀ w, (cochains E U).d ((integrate E X U).f w) = (integrate E X U).f ((Forms.total X.frame).d w)) ∧
    (∀ (w : Form I R) (σ : Integral.selected (frame E).map (U := U) 0),
      (integrate E X U).f w 0 σ = σ.val (asDelta 0) (w.val [])) ∧
    (∀ (h : IsOpen U) w, (Analytic.integrate E X h).f ((analytic X h).f w) = (integrate E X U).f w) ∧
    (∀ (S : Type) [CommRing S] [Algebra ℂ S] (Y : Sheet ℂ S I) (F : Emb S)
       (A : AlgebraicBundleCurve.Arrow X Y), Map.Commutes A.total (morphism E F A.f)
         (integrate E X univ) (integrate F Y univ))

theorem verified : Claims := by
  intro R I _ _ _ X E U
  exact ⟨(integrate E X U).chain,constant E X U,analytic_eq E X,fun _ _ _ Y F => square E X F Y⟩

end SharpPeriods.AlgebraicBundleStokes
