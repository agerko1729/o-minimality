module

public import PeriodCompactRows.Motion

@[expose] public section

/-!
# Horizontal coordinates on a punctured collar
-/

noncomputable section

namespace SharpPeriods.CompactRows

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)

abbrev atDisc (z : ℂ) := Complex.exp (logCoord c z)
abbrev value (v : Sect P) (z : ℂ) := (u.cover.b z).symm (v (u.cover.p z))
abbrev High (z : ℂ) (a : ℝ) := a<z.im

theorem constant {T : Type} {m : ℂ → T} {a : ℝ} (h : ∀ z,High z a → ∀ᶠ w in 𝓝 z,m w=m z)
    {z w : ℂ} (hz : High z a) (hw : High w a) : m z=m w := by
  let _ : TopologicalSpace T := ⊥
  let _ := discreteTopology_bot T
  exact (convex_halfSpace_im_gt a).isPreconnected.constant
    (fun x hx => (continuousAt_const.congr_of_eventuallyEq (h x hx)).continuousWithinAt) hz hw

theorem equal {U : Set (Point S)} {a : ℝ} (g : 0≤a) (k : ∀ z,High z a → u.cover.p z∈U)
    {v : Sect P} (h : Flat P U v) {z w : ℂ} (hz : High z a) (hw : High w a) :
    value u v z=value u v w := by
  let Y := BoundaryTransport.pull D u.C u.A u.Y
  have ct (z : ℂ) (hz : High z a) : ContinuousAt u.cover.p z :=
    HodgeComparison.curve_continuous (Y.analytic z (lt_of_le_of_lt g hz))
  refine constant (fun y hy => ?_) hz hw
  obtain ⟨r,⟨R,hR,hr⟩,t⟩ := D.image.identify.cover_flat Y y (lt_of_le_of_lt g hy) (value u v y)
  have b : v (u.cover.p y)=r (u.cover.p y) := ((u.cover.b y).apply_symm_apply _).symm.trans t.self_of_nhds
  let E := {s : ℂ | High s a ∧ u.cover.p s∈R}
  have p : E∈𝓝 y := inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hy) ((ct y hy).eventually hR)
  filter_upwards [RelativeBetti.joins ℂ y E p,t] with s hs ts
  obtain ⟨γ,q⟩ := hs
  let δ := γ.map' (f:=u.cover.p) (fun _ ⟨i,e⟩ => (ct _ (e ▸ (q i).1)).continuousWithinAt)
  have h₁ := (BettiModel.flat P.space P.degree P.stable _ _).mp h δ (fun i => k _ (q i).1)
  have h₂ := (BettiModel.flat P.space P.degree P.stable _ _).mp hr δ (fun i => (q i).2)
  apply (u.cover.b s).injective
  exact ((u.cover.b s).apply_symm_apply _).trans (h₁.symm.trans ((congrArg (Move P δ) b).trans (h₂.trans ts.symm)))

theorem periodic (v : Sect P) {z : ℂ} (hz : 0<z.im) :
    value u v (z+1)=value u v z ᵥ* u.Y.M := by
  rw [←mulVec_transpose]
  apply (u.cover.b (z+1)).injective
  have t := u.cover.shift z hz (value u v z)
  have r : HEq (v (u.cover.p (z+1))) (v (u.cover.p z)) := by rw [u.cover.periodic z hz]
  exact ((u.cover.b _).apply_symm_apply _).trans
    (eq_of_heq (r.trans ((heq_of_eq ((u.cover.b z).apply_symm_apply _).symm).trans t.symm)))

end SharpPeriods.CompactRows
