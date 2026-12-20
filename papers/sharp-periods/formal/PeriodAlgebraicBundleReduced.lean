module

public import PeriodAlgebraicBundleReduced.Germs

@[expose] public section

/-! # Smoothness of the reduction is stable under Zariski localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Topology Schemes AlgebraicGeometry
variable {X Y Z : Scheme.{0}}
/-- The reduced closed subscheme with the same underlying space is smooth over the base. -/
def SmoothReduction (p : X ⟶ Y) : Prop :=
  ∃(T:Scheme) (j:T⟶X),AlgebraicGeometry.IsReduced T ∧ IsClosedImmersion j ∧
    AlgebraicGeometry.Surjective j ∧ Smooth (j ≫ p)
variable {p : X ⟶ Y} (h : SmoothReduction p)
include h
theorem SmoothReduction.restrict (i : Z ⟶ X) [IsOpenImmersion i] : SmoothReduction (i ≫ p) := by
  obtain ⟨T,j,hT,hi,hs,hu⟩ := h
  have := hT
  have := hi
  have := hs
  have := hu
  refine ⟨pullback j i,pullback.snd j i,isReduced_of_isOpenImmersion (pullback.fst j i),
    inferInstance,inferInstance,?_⟩
  rw [← pullback.condition_assoc]
  infer_instance

theorem SmoothReduction.base (i : Z ⟶ Y) [IsOpenImmersion i] :
    SmoothReduction (pullback.snd p i) := by
  obtain ⟨T,j,hT,hi,hs,hu⟩ := h.restrict (pullback.fst p i)
  refine ⟨T,j,hT,hi,hs,?_⟩
  let v := j ≫ pullback.snd p i
  have : Smooth (v ≫ i) := by rw [show v ≫ i = j ≫ pullback.fst p i ≫ p by
    dsimp only [v];rw [Category.assoc,pullback.condition]];exact hu
  let e := IsOpenImmersion.isPullback_lift_id (v ≫ i) i (by rintro _ ⟨x,rfl⟩;exact ⟨v x,rfl⟩)
  have he : e.isoPullback.hom ≫ pullback.fst i (v ≫ i) = v := by
    apply (cancel_mono i).mp
    rw [Category.assoc,pullback.condition,← Category.assoc,e.isoPullback_hom_snd,Category.id_comp]
  change Smooth v
  rw [← he]
  infer_instance

theorem SmoothReduction.apply (i : Z ⟶ X) [IsClosedImmersion i] [AlgebraicGeometry.Surjective i]
    [AlgebraicGeometry.IsReduced Z] : Smooth (i ≫ p) := by
  obtain ⟨T,j,hT,hi,hs,hu⟩ := h
  have := hT
  have := hi
  have := hs
  have := hu
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst i j)
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i j)
  have he : i ≫ p = inv (pullback.fst i j) ≫ pullback.snd i j ≫ j ≫ p := by
    rw [← pullback.condition_assoc,IsIso.inv_hom_id_assoc]
  rw [he]
  infer_instance

end SharpPeriods.AlgebraicBundleReduced


end

/-! ## Reduction of an affine intersection -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open CategoryTheory AlgebraicGeometry
open scoped Topology Schemes AlgebraicGeometry
open Schemes
open AlgebraicBundleSmooth (opened)
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
theorem ring (h : SmoothReduction (Spec.map (CommRingCat.ofHom (algebraMap K R)))) :
    Algebra.Smooth K (R ⧸ (⊥:Ideal R).radical) := by
  let I := (⊥:Ideal R).radical
  let v := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion v := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : AlgebraicGeometry.Surjective v := ⟨(PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical
    (I:=I) le_rfl).2⟩
  have : _root_.IsReduced (R ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical _)
  have e := h.apply v
  dsimp only [v] at e
  rw [← Spec.map_comp] at e
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap K (R ⧸ I)))).mp e)
variable {X Y Z : Schemes.Space}
theorem reduction_region (p : X ⟶ Z) (i : Y ⟶ X) [Mono i.left] (hp : SmoothReduction p.left) (hi : SmoothReduction (i ≫ p).left)
    {W : X.left.Opens} {r : Prop} (A : Region i W r) : SmoothReduction (A.into ≫ p).left := by
  by_cases h : r
  · obtain ⟨v,hv⟩ := A.factors h
    have he : v.left ≫ i.left = A.into.left := congrArg Over.Hom.left hv
    have : Mono v.left := mono_of_mono_fac he
    have : IsOpenImmersion v.left := opened (W := i.left ⁻¹ᵁ W) v (by
      rintro _ ⟨x,rfl⟩
      change (v.left ≫ i.left) x ∈ W
      rw [he];exact A.inside (mem_range_self x)) (by
        intro T g hg
        obtain ⟨j,hj⟩ := A.universal T (g ≫ i) (by rintro _ ⟨x,rfl⟩;exact hg (mem_range_self x)) (fun _ => ⟨g,rfl⟩)
        refine ⟨j,Over.OverMorphism.ext ?_⟩
        apply (cancel_mono i.left).mp
        change (j.left ≫ v.left) ≫ i.left = _
        rw [Category.assoc,he];exact congrArg Over.Hom.left hj)
    rw [← hv,Category.assoc]
    exact hi.restrict v.left
  have : IsOpenImmersion A.into.left := opened A.into A.inside fun T g hg =>
    A.universal T g hg fun a => (h a).elim
  exact hp.restrict A.into.left

theorem region {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (i : Y ⟶ X)
    [Mono i.left] (hp : SmoothReduction p.left) (hi : SmoothReduction (i ≫ p).left) {m} {C : Cover X m} (A : Regions C i)
    : SmoothSupport (A.covering p) := by
  intro j
  let f := (A j).into ≫ p
  have h : SmoothReduction (specMap (algebraMapOf f)).left := by rw [spec_recover];exact reduction_region p i hp hi (A j)

  exact ring (K:=K) (R:=(A.covering p).ring j) h

end SharpPeriods.AlgebraicBundleReduced


end

/-! ## Full comparison for schemes with smooth reductions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundleSheaf (IsoClaim)
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (hr : RegularSingular D.F)
variable (hp : SmoothReduction P.p.left) (hi : SmoothReduction (P.i ≫ P.p).left)

include hp hi in
theorem intersections : ReducedSmooth D := by
  intro C _ A
  let U := AlgebraicBundleClasses.test D C
  have : IsOpenImmersion U.enter.left := inferInstanceAs (IsOpenImmersion (Op.chart C.U).enter.left)
  have hh : SmoothReduction (U.mark P.p P.i ≫ U.projection P.p).left := by
    rw [Schemes.pullMap_snd]
    exact hi.base U.enter.left
  exact region _ _ (hp.base U.enter.left) hh A.regions

variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
attribute [local instance] AlgebraicBundleIntrinsic.compact
include hr hp hi in
theorem reduction : IsoClaim D := full D hr (intersections D hp hi)

structure Claims : Prop where
  cofinal : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (D : GeometricPeriods.Image P)
    (h : RegularSingular D.F), Spans D h → IsoClaim D
  reduced : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left],
    SmoothReduction P.p.left → SmoothReduction (P.i ≫ P.p).left →
      (∀ d : ℤ,IsoClaim (GeometricGlobal.image P d)) ∧
      ∀D : GeometricPeriods.Image P, RegularSingular D.F → IsoClaim D

theorem verified : Claims where
  cofinal D h g := isomorphism D h g
  reduced := by
    intro S _ P _ _ hp hi
    exact ⟨fun d => reduction _ (GeometricGlobal.regular _ d) hp hi,fun D h => reduction D h hp hi⟩

end SharpPeriods.AlgebraicBundleReduced
