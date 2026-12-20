module

public import PeriodAlgebraicBundleOrigin.Bonds
public import PeriodGeometricDiagram.Coordinates

@[expose] public section

/-! # An analytic comparison on a general smooth parameter locus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
namespace Bond
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] [Algebra.Smooth ℂ K]
variable {C F q S k} [∀i,Algebra.Smooth K (S.R i)]
    (H : Bond C F q S k univ) (A : AlgebraicBundleCut.Ready S k)
open FreeConnection

abbrev first := model A.D (AlgebraicBundleRealization.connection A)
abbrev second (C : Chart M) (q : C.ring →ₐ[ℂ] K) (F : Connection M) :=
  model A.D (ArithmeticPullback.connection C q F)
def equiv (y : Schemes.Point (space K)) : AlgebraicBundle.Dual (sheaf K A.r) y ≃ₗ[ℂ]
    AlgebraicBundle.Dual (sheaf K C.r) y :=
  (FreeConnection.row y A.r).trans ((A.row (read y)).symm.trans
    ((H.covector (read y)).trans ((affine C q A.D F).equiv y)))

omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem equiv_apply (y : Schemes.Point (space K)) (b : Cycle S k (read y)) :
    H.equiv A y ((FreeConnection.row y A.r).symm (A.row (read y) b)) =
      (affine C q A.D F).equiv y (H.covector (read y) b) := by
  unfold equiv
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  rfl

def iso : RationalTransport.Iso (first A) (second A C q F) where
  equiv := H.equiv A
  flat O ho g hg := by
    apply RationalTransport.localized
    intro y hy
    let x := read y
    let b := (A.row x).symm (FreeConnection.row y A.r (g y))
    obtain ⟨V,hV,hx,u,hu,he⟩ := initial F (place C q x) (H.covector x b)
    let W := place C q ⁻¹' V
    have hw : IsOpen W := hV.preimage (place C q).continuous
    have par : Parallel S W k (H.solution u) := by
      have e := H.along hV u hu
      rw [univ_inter] at e
      exact e
    let d : DualSection (sheaf K A.r) :=
      dual fun z => A.row (read z) (H.solution u (read z))
    have hd : AlgebraicBundle.Horizontal (first A) (read ⁻¹' W) d :=
      FreeConnection.Solves.horizontal (AlgebraicBundleTransport.solves A W hw _ par)
    have hv : read ⁻¹' W ∈ 𝓝 y := ((affine C q A.D F).continuous.continuousAt (hV.mem_nhds hx))
    have eq : d y = g y := by
      change (FreeConnection.row y A.r).symm (A.row x ((H.covector x).symm (u (place C q x)))) = _
      rw [he,LinearEquiv.symm_apply_apply]
      unfold b
      rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    refine ⟨_,hx,_,(affine C q A.D F).solutions hu,?_⟩
    filter_upwards [AlgebraicBundle.unique (first A) y (ho.mem_nhds hy) hv hg hd eq.symm] with z e
    change H.equiv A z (g z) = _
    rw [e]
    exact (H.equiv_apply A z (H.solution u (read z))).trans (congrArg
      ((affine C q A.D F).equiv z) ((H.covector (read z)).apply_symm_apply (u (place C q (read z)))))
end Bond
end SharpPeriods.AlgebraicBundleOrigin


end

/-! ## Transporting relative classes to regular sections on a locus with cohomology bases -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
namespace Bond
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] [Algebra.Smooth ℂ K]
variable {C F q S k} [∀i,Algebra.Smooth K (S.R i)]
    (H : Bond C F q S k univ) (A : AlgebraicBundleCut.Ready S k)
open FreeConnection

include A in
theorem realize [IsDomain K] (hF : RegularSingular F) (E : S.Presentation) (v : S.H k) :
    ∃ w,AlgebraicBundleApproach.Represents S E H.row v w := by
  let f := H.iso A
  have h : Rational (first A) :=
    IntegralTraits.rational _ (FreeConnection.Arithmetic.global (AlgebraicBundleRealization.arithmetic A))
  have h' : RegularSingular (second A C q F) :=
    singular _ _ _ _ ((AffineArithmetic.chart_regular C F).mpr ((AlgebraicBundle.singular_iff F).mp hF C))
  obtain ⟨e,he,_⟩ := AlgebraicBundleRestriction.comparison f h h'
  let u := GeometricDiagram.section_ A v
  obtain ⟨w,hw⟩ := AlgebraicBundleRestriction.sections K C.r (e.inv.app ⊤ (section_ u))
  refine ⟨w,fun x => ?_⟩
  obtain ⟨y,rfl⟩ : ∃y : Schemes.Point (space K), FreeConnection.read y = x := ⟨Schemes.specMap x, Schemes.affineEquiv.left_inv _⟩
  intro b
  let B := (FreeConnection.row y A.r).symm (A.row (read y) b)
  have t := he.1.2 ⊤ (section_ u) y (by trivial) (f.equiv y B)
  rw [← hw] at t
  change (f.equiv y B).eval (section_ w) = ((f.equiv y).symm (f.equiv y B)).eval (section_ u) at t
  rw [LinearEquiv.symm_apply_apply] at t
  have eq := (lift_eval _ _ (at_full y) w).symm.trans (t.trans (lift_eval _ _ (at_full y) u))
  change FreeConnection.value y (FreeConnection.row y C.r (H.equiv A y B)) w =
    FreeConnection.value y (FreeConnection.row y A.r B) u at eq
  unfold B at eq
  rw [H.equiv_apply,LinearEquiv.apply_symm_apply] at eq
  change FreeConnection.value y (FreeConnection.row y C.r ((FreeConnection.row y C.r).symm (H.row _ b))) w = _ at eq
  rw [LinearEquiv.apply_symm_apply] at eq
  exact eq.trans ((GeometricDiagram.eval A v y b).trans (AlgebraicBundlePeriod.realize S E A _ v b).symm)

end Bond
end SharpPeriods.AlgebraicBundleOrigin
