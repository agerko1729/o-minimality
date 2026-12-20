module

public import PeriodDeligneCurveNormalization
public import PeriodDeligneUniqueModification

@[expose] public section

/-! # The intrinsic normalization and closed subsets of curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveConductor
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneCurveNormalization
open DeligneDimensionOne (Curve chart)
open DeligneExceptional (Unique)
open DeligneMarked (Mark)
variable (X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
open DeligneGenericNormalization (source field)
theorem onto : Function.Surjective (resolve X).left := by
  have t : genericPoint X.left∈range (resolve X).left := by
    let x := IsLocalRing.closedPoint (field X.left)
    refine ⟨(source X.left).toNormalization x,?_⟩
    change ((source X.left).toNormalization≫(source X.left).fromNormalization) x=_
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  apply range_eq_univ.mp
  have c : IsClosed (range (resolve X).left) := (resolve X).left.isClosedMap.isClosed_range
  exact univ_subset_iff.mp ((genericPoint_spec X.left).def ▸ closure_minimal (singleton_subset_iff.mpr t) c)
variable [IsSeparated X.hom] (s:Curve X)
include s
theorem compact : CompactSpace X.left := by
  have := smooth X s
  have := (DeligneSmoothCurves.model (normalized X)).compact
  exact (onto X).compactSpace (resolve X).left.continuous

theorem closed {U:Set X.left} (h:IsClosed U) (t:U≠univ) : U.Finite := by
  have := smooth X s
  have := (DeligneSmoothCurves.model (normalized X)).compact
  let f := (resolve X).left
  have a : f ⁻¹' U≠univ := fun e => t ((onto X).preimage_injective (e.trans (preimage_univ).symm))
  rw [←(onto X).image_preimage U]
  exact (DelignePunctures.closed (X:=normalized X) (h.preimage f.continuous) a).image _

theorem marking {Y:Space} (i:Y⟶X) [IsClosedImmersion i.left] :
    PurePunctured.Compactification.Allowed (range (along i)) := by
  by_cases h : range i.left=univ
  · right
    have : AlgebraicGeometry.Surjective i.left := ⟨range_eq_univ.mp h⟩
    have : IsIso i.left := isIso_of_isClosedImmersion_of_surjective i.left
    refine eq_univ_of_forall fun x => (origin_mem ..).mpr ?_
    rw [h];trivial
  left
  apply Set.Finite.of_finite_image (f:=origin) _ origin_injective.injOn
  refine (closed X s i.left.isClosedEmbedding.isClosed_range h).subset ?_
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨origin x,rfl⟩
end SharpPeriods.DeligneCurveConductor


end

/-! ## The conductor gives a nonempty open of unique complex lifts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveConductor
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneCurveNormalization
open DeligneDimensionOne (Curve chart)
open DeligneExceptional (Unique)
open DeligneMarked (Mark)
variable (X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
attribute [local instance] DeligneGenericNormalization.overSections
open scoped AffineRings
variable (U:X.left.Opens) (h:IsAffineOpen U) [Nonempty U]
include h in
theorem singles : ∃W:Set X.left,W.Nonempty ∧ IsOpen W ∧ DeligneFiniteSection.Single (resolve X) W := by
  let C := chart X U h
  let D := patch X U h
  let f := transition X U h
  have a := normalizes X U h
  have : IsDomain C.ring := inferInstanceAs (IsDomain Γ(X.left,U))
  have : IsDomain D.ring := (DeligneGenericNormalization.affineEquiv X.left U h).symm.injective.isDomain _
  obtain ⟨r,hr,t⟩ := DeligneNormalization.nonzero f a
  let W := range ((principal r).left≫C.enter.left)
  have v (y:Character C.ring) : origin (C.map y)∈W ↔ y r≠0 := by
    change C.enter.left (origin (specMap y))∈range (⇑C.enter.left ∘ ⇑(principal r).left) ↔ _
    rw [range_comp,C.enter.left.isOpenEmbedding.injective.mem_set_image,principal_mem];rfl
  obtain ⟨y,hy⟩ := DeligneQuasiFinite.witness r t
  refine ⟨W,⟨_,(v y).mpr hy⟩,((principal r).left≫C.enter.left).opensRange.isOpen,?_⟩
  have sq (w:Character D.ring) : along (resolve X) (D.map w)=C.map (w.comp f) := by
    change (specMap w≫D.enter)≫resolve X=specMap (w.comp f)≫C.enter
    rw [Category.assoc,←commutes X U h,←Category.assoc,←spec_comp]
  intro x hx
  have m : x∈range C.map := by
    rw [C.image]
    obtain ⟨z,hz⟩ := hx
    exact ⟨(principal r).left z,hz⟩
  obtain ⟨u,rfl⟩ := m
  obtain ⟨w,e,j⟩ := DeligneNormalization.point f a.inj u r hr ((v u).mp hx)
  refine ⟨D.map w,(sq w).trans (congrArg C.map e),fun z hz => ?_⟩
  have l : z∈range D.map := by
    rw [D.image,show D.support=(resolve X).left ⁻¹ᵁ U from Chart.support_open_eq ..]
    change origin (along (resolve X) z)∈(U:Set X.left)
    rw [hz,←show C.support=U from Chart.support_open_eq ..]
    exact ⟨origin (specMap u),rfl⟩
  obtain ⟨b,rfl⟩ := l
  exact congrArg D.map (j _ (C.embedding.injective ((sq b).symm.trans hz)))
end SharpPeriods.DeligneCurveConductor


end

/-! ## Normalization is a finite modification of the original curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveConductor
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneCurveNormalization
open DeligneDimensionOne (Curve chart)
open DeligneExceptional (Unique)
open DeligneMarked (Mark)
variable (X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
variable [IsSeparated X.hom] (s:Curve X)
include s in
theorem exceptional : ∃E:Mark X,E.Finite ∧ Unique (resolve X) E := by
  let x := genericPoint X.left
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨_,hx⟩⟩
  obtain ⟨W,v,o,h⟩ := singles X U hU
  have t : Wᶜ≠univ := fun e => ((show v.choose∈Wᶜ by rw [e];trivial) v.choose_spec)
  refine ⟨origin ⁻¹' Wᶜ,(closed X s o.isClosed_compl t).preimage origin_injective.injOn,?_⟩
  exact fun y hy => h y (not_not.mp hy)

structure Claims : Prop where
  exceptional : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom],Curve X → ∃E:Mark X,E.Finite ∧ Unique (resolve X) E
  proper_closed : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom],Curve X → ∀U:Set X.left,IsClosed U → U≠univ → U.Finite
  marked : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] (_:Curve X) (i:Y⟶X) [IsClosedImmersion i.left],
      PurePunctured.Compactification.Allowed (range (along i))
theorem verified : Claims := ⟨@exceptional,fun X _ _ _ s _ => closed X s,fun X _ _ _ _ s i _ => marking X s i⟩
end SharpPeriods.DeligneCurveConductor
