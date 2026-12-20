module

public import PeriodDeligneConstantCurves

@[expose] public section

/-! # Open embeddings on actual scheme fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenFamilies
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)
variable (u:Map A B) (x:Character K)
omit [Algebra.FiniteType ℂ K]
theorem cartesian : IsPullback (u.point x).left (inclusion A.p (specMap x)).left
    (inclusion B.p (specMap x)).left u.f.left := by
  have h:IsPullback (A.top x).hom (inclusion A.p (specMap x)).left (specMap x).left A.p.left :=
    (IsPullback.of_hasPullback _ _).flip
  have k:IsPullback (B.top x).hom (inclusion B.p (specMap x)).left (specMap x).left B.p.left :=
    (IsPullback.of_hasPullback _ _).flip
  have a:(u.point x).left≫(inclusion B.p (specMap x)).left=(inclusion A.p (specMap x)).left≫u.f.left:=
    congrArg Over.Hom.left (u.square _)
  apply IsPullback.of_right _ a k
  rw [(u.point x).w,←Over.comp_left,u.commutes]
  exact h

theorem open_fiber [IsOpenImmersion u.f.left] : IsOpenImmersion (u.point x).left :=
  IsOpenImmersion.of_isPullback (cartesian u x).flip inferInstance
theorem image : range (along (u.point x))=pre (inclusion B.p (specMap x)) (range (along u.f)) := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩;exact ⟨_,(u.apply _ z).symm⟩
  rintro ⟨z,hz⟩
  have e:z∈range (along (inclusion A.p (specMap x))) := by
    rw [fiber_range]
    change along A.p z=specMap x
    rw [←u.base,hz]
    exact (fiber_range B.p (specMap x)).subset (mem_range_self y)
  obtain ⟨w,rfl⟩:=e
  exact ⟨w,along_inj (inclusion B.p (specMap x)) ((u.apply _ w).trans hz)⟩

variable (A B) in
structure Open where
  f:A.X⟶B.X
  square:f≫B.p=A.p
  [openImmersion:IsOpenImmersion f.left]
attribute [instance] Open.openImmersion

namespace Open
variable (T:Open A B)
def support : TopologicalSpace.Closeds B.X.left:=⟨closure (T.f.left '' range A.i.left),isClosed_closure⟩
abbrev model:=replace B (DeligneClosedSupports.inclusion T.support)
theorem equal : marks A=pre T.f (marks T.model) := by
  have : LocallyOfFiniteType A.Y.hom:=RelativeBetti.IntegralChains.of_closed A.i
  rw [show marks A=origin ⁻¹' range A.i.left from closed_image A.i,
    show marks T.model=complex T.support from DeligneClosedSupports.points _]
  have p:=T.f.left.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image (range A.i.left)
  rw [A.i.left.isClosedEmbedding.isClosed_range.closure_eq] at p
  rw [p]
  ext y
  change T.f.left (origin y)∈T.support ↔ origin (along T.f y)∈T.support
  rw [origin_along]
def map : Map A T.model:=⟨T.f,T.square,fun _ hy => T.equal.subset hy⟩
abbrev removed := pre (inclusion B.p (specMap x)) (range (along T.f))ᶜ
theorem outside : T.removed x=(range (along (T.map.point x)))ᶜ := by
  rw [image]
  rfl
include T in
theorem separated [IsSeparated B.p.left] : IsSeparated A.p.left := by
  rw [←T.square,Over.comp_left];infer_instance
end Open

end SharpPeriods.DeligneOpenFamilies


end

/-! ## Fiber compactifications from a family of open immersions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenFamilies
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)
namespace Open
variable (T:Open A B) [SmoothOfRelativeDimension 1 B.p.left] (p:Proper B)
    (x:Character K) (v:(T.removed x).Finite)
abbrev compactification : Compactification (A.top x) where
  X:=B.top x
  integral:=(p x).2
  smooth:=inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd B.p.left (specMap x).left))
  projective:=(DeligneIntrinsicFamilies.projective B p x).1
  i:=T.map.point x
  openImmersion:=by
    have : IsOpenImmersion T.map.f.left := T.openImmersion
    exact open_fiber T.map x
  Z:=v.toFinset
  image:=by
    change range (along (T.map.point x))=(↑v.toFinset)ᶜ
    rw [Finite.coe_toFinset,T.outside,compl_compl]
abbrev narrow:=∀z:Character K,(T.removed z).Subsingleton
variable [IsSeparated B.p.left]
omit [Algebra.FiniteType ℂ K] in
include T p in
theorem small (w:∀z:Character K,(T.removed z).Finite) : Curves A := by
  have:=T.separated
  refine ⟨fun z => ?_⟩
  let r:=T.compactification p z (w z)
  have:=r.domain
  have:=r.regular
  exact DeligneDimensionBound.integral (.inl (DeligneDimensionOne.smooth _))
omit [Algebra.FiniteType ℂ K] in
omit [IsSeparated B.p.left] in
include T p in
theorem statuses (w:∀z:Character K,(T.removed z).Finite) :
    (A.mark x=univ) ∨ ((A.mark x).Finite ∧ (T.model.mark x).Finite) := by
  have a:A.mark x=pre (T.map.point x) (T.model.mark x) := T.map.marking x T.equal
  let D:=T.compactification p x (w x)
  have := D.integral
  have := D.smooth
  have := D.projective
  have : IsOpenImmersion (T.map.point x).left:=D.openImmersion
  have b := (PurePunctured.proper D.X).marking (fiberMap T.model.p (specMap x) T.model.i)
  change (T.model.mark x).Finite ∨ T.model.mark x=univ at b
  rw [a]
  rcases b with b|b
  · exact .inr ⟨b.preimage (along_inj (T.map.point x)).injOn,b⟩
  left;rw [b];rfl
end Open

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A B:Family K} (T:Open A B) [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left],
    Proper B → (∀x:Character K,(T.removed x).Finite) → Curves A ∧
    ∀x:Character K,(A.mark x=univ) ∨ ((A.mark x).Finite ∧ (T.model.mark x).Finite)
theorem verified : Claims := fun T _ _ p w => ⟨T.small p w,fun x => T.statuses p x w⟩

end SharpPeriods.DeligneOpenFamilies
