module

public import PeriodDeligneCurveStratification
public import PeriodDeligneAscent

@[expose] public section

/-! # Interchanging the two geometric representatives of a repeated base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveTransfer
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneCurveDimension (Small)
open DeligneSystems (Admissible)
open DeligneFiberSystems (system)
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict)
open DeligneCurveBase (Curves structureOn)
variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {K L:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine K⟶S) (t:affine L⟶affine K)

open DeligneCurveLocalization (model SmallFibers ofBase descends)
open DeligneCurveSources (start length)
open IntrinsicFibers (Product)

variable [SmallFibers p]
open DeligneCurveLocalization (comparison arrow matching)
open DeligneCurveStratification (Works Stratified Concludes)
variable (v:Supports p i (range (t≫g).left)) (w:(model p i g).supports (range t.left))
    (k d l:ℕ)
theorem repeated :
    Admissible (structureOn (model p i g) t w k) d l ↔ Admissible (ofBase p i (t≫g) v k) d l :=
  ⟨descends p i g t v w k,DeligneOpenCurveSystems.projects (arrow p i g t v w k)
    (matching p i g t v w k) (fun x=>((comparison p i g t).bijective x k).2)⟩

variable [Smooth (affine K).hom] (u:Supports p i (range g.left))
theorem base_change :
    (Admissible (ofBase p i g u k) d l → Admissible (ofBase p i (t≫g) v k) d l) ∧
    (∀[Etale t.left] [IsProper t.left],Function.Surjective t.left →
      Admissible (ofBase p i (t≫g) v k) d l → Admissible (ofBase p i g u k) d l) := by
  let P:=change p i k g u
  let B:=model p i g
  have a:B.supports univ:=u.restricted _ _ g Subset.rfl
  have w:B.supports (range t.left):=a.mono (preimage_mono (subset_univ _))
  let Q:=B.into t w k
  have : LocallyOfFiniteType (pull P.p t).hom:=Q.finite
  have : CompactSpace (pull P.p t).left:=Q.compact
  have b:MixedInverseImage.Stable P t:=Q.stable
  have z:=repeated p i g t v w k d l
  rw [DeligneFiberSystems.computes] at z
  change Admissible (system (MixedInverseImage.change P t b)) d l ↔ _ at z
  constructor
  · intro h
    apply z.mp
    exact DeligneAscent.pull (DeligneFiberSystems.compatible P t b) (MixedInverseImage.canonical P t b 0 0).1.rational h
  intro _ _ y h
  exact DeligneFiberSystems.descent P t b y (z.mpr h)

end SharpPeriods.DeligneCurveTransfer


end

/-! ## Functorial transfer of intrinsic admissible systems -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveTransfer
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneCurveDimension (Small)
open DeligneSystems (Admissible)
open DeligneFiberSystems (system)
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict)
open DeligneCurveBase (Curves structureOn)
variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {K L:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine K⟶S) (t:affine L⟶affine K)

open DeligneCurveLocalization (model SmallFibers ofBase descends)
open DeligneCurveSources (start length)
open IntrinsicFibers (Product)

variable [SmallFibers p]
open DeligneCurveLocalization (comparison arrow matching)
open DeligneCurveStratification (Works Stratified Concludes)
variable [Smooth (affine K).hom]
def Ready:=∃u:Supports p i (range g.left),∀k,Admissible (ofBase p i g u k) (start k) (length k)
theorem ascending (s:Ready p i g):Ready p i (t≫g):=by
  obtain ⟨u,a⟩:=s
  have v:Supports p i (range (t≫g).left):=u.mono (preimage_mono (by rw [range_comp_left];exact image_subset_range ..))
  exact ⟨v,fun k=>(base_change p i g t v k _ _ u).1 (a k)⟩
theorem descending [Etale t.left] [IsProper t.left] (a:Function.Surjective t.left)
    (s:Ready p i (t≫g)):Ready p i g:=by
  obtain ⟨v,h⟩:=s
  have u:Supports p i (range g.left):=by
    rwa [range_comp_left,a.range_eq,image_univ] at v
  exact ⟨u,fun k=>(base_change p i g t v k _ _ u).2 a (h k)⟩

def Claims:=∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {K L:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine K⟶S) (t:affine L⟶affine K) [SmallFibers p] [Smooth (affine K).hom],
    (Ready p i g → Ready p i (t≫g)) ∧
    (∀[Etale t.left] [IsProper t.left],Function.Surjective t.left → Ready p i (t≫g) → Ready p i g)
theorem verified : Claims:=by
  intro _ _ _ _ _ _ _ p i _ _ _ _ _ _ _ _ _ _ g t _ _
  exact ⟨ascending p i g t,fun a s=>descending p i g t a s⟩

end SharpPeriods.DeligneCurveTransfer
