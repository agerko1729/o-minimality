module

public import PeriodAlgebraicBundleCoherent.Model

@[expose] public section

/-! # Free sheaf isomorphisms intertwine covariant derivatives on their module of sections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle FreeConnection
namespace Free
theorem sections (r : ℕ) : Bijective (section_ (A := K) (r := r)) := by
  refine ⟨fun a b h => ?_,AlgebraicBundleRestriction.sections K r⟩
  let _ : Algebra ℂ (Op.ring (full K)) := (Op.chart (full K)).algebra
  funext i
  apply (fromRing_bijective (A := K)).1
  exact (copy_repr _ (localFrame (full K) r) a i).symm.trans
    ((congrArg (fun x => (localFrame (full K) r).repr x i) h).trans (copy_repr _ _ b i))

variable {n t : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
    (F : FormalConnection.Flat K (Fin r → K)) (J : FormalConnection.Flat K (Fin t → K))
    (e : sheaf K r ≅ sheaf K t)
    (a : (Fin r → K) → Fin t → K) (he : ∀w,e.hom.app ⊤ (section_ w)=section_ (a w))

include he in
theorem bijective : Bijective a := by
  have h : Bijective (e.hom.app ⊤) := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  constructor
  · intro x y g
    apply (sections r).1
    apply h.1
    rw [he,he,g]
  intro x
  obtain ⟨v,hv⟩ := h.2 (section_ x)
  obtain ⟨u,rfl⟩ := (sections r).2 v
  exact ⟨u,(sections t).1 ((he u).symm.trans hv)⟩

include he in
theorem intertwines (hf : RationalMorphism.Flat (model D J) (model D F) e.hom)
    (i : Fin n) (w : Fin r → K) :
    J.apply (D.component i) (a w) = a (F.apply (D.component i) w) := by
  let U := full K
  let _ : Algebra ℂ (Op.ring U) := (Op.chart U).algebra
  obtain ⟨δ,hδ⟩ := AlgebraicBundleAction.Restriction.prolong (fromRing U)
    (RingHom.Etale.of_bijective fromRing_bijective) (D.component i)
  have f := flat_component D F (fromRing U) (localFrame U r) δ hδ w
  have j := flat_component D J (fromRing U) (localFrame U t) δ hδ (a w)
  have g := hf U δ (section_ w)
  change ((model D J).affine U).apply δ (e.hom.app ⊤ (section_ w)) =
    e.hom.app ⊤ (((model D F).affine U).apply δ (section_ w)) at g
  rw [he] at g
  apply (sections t).1
  exact j.symm.trans (g.trans ((congrArg (e.hom.app ⊤) f).trans (he _)))
end Free
end SharpPeriods.AlgebraicBundleCoherent


end

/-! ## The comparison and its differential in cohomology bases -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]
namespace Model
variable {S} (V : Model S k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
variable [IsDomain K] [∀i,Algebra.Smooth K (S.R i)] (A : AlgebraicBundleCut.Ready S k)
open FreeConnection AlgebraicBundleRealization
abbrev transfer := (V.map A.D).comp (basis A).toLinearMap
def Corresponds (e : sheaf K A.r ≅ sheaf K V.size) :=
  RationalMorphism.Flat (model A.D V.flat) (model A.D (connection A)) e.hom ∧
  ∀w,e.hom.app ⊤ (FreeConnection.section_ w)=FreeConnection.section_ (V.transfer A w)
theorem iso : ∃e, Corresponds V A e := by
  let H := V.H
  let f := H.iso A
  have h : Rational (Bond.first A) := IntegralTraits.rational _ (FreeConnection.Arithmetic.global (arithmetic A))
  have h' : RegularSingular (Bond.second A V.C V.q V.F) := ArithmeticPullback.singular _ _ _ _
    ((AffineArithmetic.chart_regular V.C V.F).mpr ((AlgebraicBundle.singular_iff V.F).mp V.regular V.C))
  obtain ⟨e,⟨he,_,hg⟩,_⟩ := RationalMorphism.regular_iso f h h'
  refine ⟨e.symm,hg,fun w => ?_⟩
  let u := basis A w
  have hu : GeometricDiagram.section_ A u=w := (basis A).injective (GeometricDiagram.expanded A u)
  apply RationalMorphism.separates
  intro y hy c
  let x := FreeConnection.read y
  let j := (A.row x).trans ((FreeConnection.row y A.r).symm.trans (f.equiv y))
  obtain ⟨b,rfl⟩ := j.surjective c
  let B := (FreeConnection.row y A.r).symm (A.row x b)
  have v := he.2 ⊤ (FreeConnection.section_ w) y hy (f.equiv y B)
  change _ = ((f.equiv y).symm (f.equiv y B)).eval _ at v
  rw [LinearEquiv.symm_apply_apply] at v
  refine v.trans ?_
  rw [section_eval,section_eval]
  change FreeConnection.value y (FreeConnection.row y A.r B) w =
    FreeConnection.value y (FreeConnection.row y _ (H.equiv A y B)) (V.map A.D u)
  unfold B x
  rw [H.equiv_apply,LinearEquiv.apply_symm_apply]
  change _ = FreeConnection.value y (FreeConnection.row y _ ((FreeConnection.row y _).symm (H.row x b))) _
  rw [LinearEquiv.apply_symm_apply]
  have g := GeometricDiagram.eval A u y b
  rw [hu] at g
  exact g.trans ((AlgebraicBundlePeriod.realize S V.E A x u b).symm.trans (V.represents A.D u x b).symm)

theorem onto_basis : Bijective (V.map A.D) := by
  obtain ⟨e,he⟩ := V.iso A
  have h := Free.bijective e (V.transfer A) he.2
  constructor
  · intro x y eq
    obtain ⟨x,rfl⟩ := (basis A).surjective x
    obtain ⟨y,rfl⟩ := (basis A).surjective y
    exact congrArg _ (h.1 eq)
  intro x
  obtain ⟨v,hv⟩ := h.2 x
  exact ⟨basis A v,hv⟩
theorem derivative_basis (i : Fin A.n) (w : S.H k) :
    V.flat.apply (A.D.component i) (V.map A.D w)=V.map A.D ((W A).d i w) := by
  obtain ⟨e,he⟩ := V.iso A
  obtain ⟨w,rfl⟩ := (basis A).surjective w
  have h := Free.intertwines A.D (connection A) V.flat e (V.transfer A) he.2 he.1 i w
  rw [AlgebraicBundleRealization.derivative] at h
  exact h.trans (congrArg (V.map A.D) (sends A i w))
end Model
end SharpPeriods.AlgebraicBundleCoherent
