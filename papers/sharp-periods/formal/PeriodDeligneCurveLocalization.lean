module

public import PeriodDeligneFixedCurves

@[expose] public section

/-! # Affine localization on an arbitrary finite-type base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveLocalization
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
    [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
    (g:affine K⟶S) (t:affine L⟶affine K)
abbrev model : Family K :=
  let B:=Hypercover.FiniteSpace.fiber (X:=⟨X⟩) (Y:=⟨affine K⟩) (Z:=⟨S⟩) p g
  { X:=pull p g, Y:=pull (i≫p) g, finite:=B.finite, compact:=B.compact, p:=pr₂ p g, i:=pullMap p g i }
def comparison : DeligneMarkedArrows.Iso (restrict (model p i g) t) (model p i (t≫g)) where
  e:=DeligneFiberChange.paste p g t
  right:=DeligneFiberChange.paste_snd ..
  equal:=by
    ext x
    change x∈range (along (pullMap (pr₂ p g) t (pullMap p g i))) ↔
      along (DeligneFiberChange.paste p g t).hom x∈range (along (pullMap p (t≫g) i))
    erw [pull_mem,pull_mem,pull_mem]
    have e := DeligneFiberChange.paste_fst p g t
    have a:along (pr₁ p (t≫g)) (along (DeligneFiberChange.paste p g t).hom x)=
        along (pr₁ p g) (along (pr₁ (pr₂ p g) t) x):=by
      unfold along
      erw [Category.assoc,e,Category.assoc]
    rw [a]

class SmallFibers : Prop where
  separated : IsSeparated p.left
  small : ∀x:Point S,Small (fiber p x)
attribute [instance] SmallFibers.separated
variable [SmallFibers p]
instance : Curves (model p i g):=
  ⟨fun x=>DeligneDimensionBound.isomorphic (SmallFibers.small (p:=p) (along g (specMap x)))
    (Canonical.iso p g (specMap x))⟩
instance : IsSeparated (model p i g).p.left:=inferInstanceAs (IsSeparated (Limits.pullback.snd p.left g.left))

variable {V:Space} [Smooth V.hom] [CompactSpace V.left] (u:V⟶S) (a:Supports p i (range u.left)) (k:ℕ)
instance : DeligneFiberSystems.Curves (change p i k u a) where
  sep:=inferInstanceAs (IsSeparated (Limits.pullback.snd p.left u.left))
  small x:=DeligneDimensionBound.isomorphic (SmallFibers.small (p:=p) (along u x)) (Canonical.iso p u x)
abbrev ofBase:=system (change p i k u a)

end SharpPeriods.DeligneCurveLocalization


end

/-! ## Testing the Hodge and weight flags after two successive base changes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveLocalization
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
    [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
    (g:affine K⟶S) (t:affine L⟶affine K)
variable [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (u:Supports p i (range (t≫g).left)) (v:(model p i g).supports (range t.left)) (k:ℕ)
def arrow : BoundaryProjection.Map (change p i k (t≫g) u) ((model p i g).into t v k) where
  cycle := (comparison p i g t).map.arrow.push k
  along γ _ _ a := (comparison p i g t).map.arrow.travels γ k a

variable [SmallFibers p]
theorem matching : DeligneDescentFlags.Maps (arrow p i g t u v k)
    (ofBase p i (t≫g) u k) (structureOn (model p i g) t v k) := by
  intro x
  erw [DeligneCurveBase.computes]
  rw [←spec_recover x]
  have : Curves (restrict (model p i g) t):=⟨fun y=>DeligneCurveBase.small (model p i g) t (specMap y)⟩
  have : IsSeparated (restrict (model p i g) t).p.left:=inferInstanceAs
    (IsSeparated (Limits.pullback.snd (model p i g).p.left t.left))
  exact DeligneCurveBase.maps (comparison p i g t).map k (algebraMapOf x)
theorem descends {d l} (r:Admissible (structureOn (model p i g) t v k) d l) :
    Admissible (ofBase p i (t≫g) u k) d l :=
  DeligneOpenCurveSystems.injects (arrow p i g t u v k) (matching p i g t u v k)
    (fun x => ((comparison p i g t).bijective x k).1) r

def Claims:=∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {K L:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L] (g:affine K⟶S) (t:affine L⟶affine K)
    [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (u:Supports p i (range (t≫g).left)) (v:(model p i g).supports (range t.left)) (k:ℕ)
    [SmallFibers p] {d l:ℕ},Admissible (structureOn (model p i g) t v k) d l → Admissible (ofBase p i (t≫g) u k) d l
theorem verified:Claims:=@descends
end SharpPeriods.DeligneCurveLocalization
