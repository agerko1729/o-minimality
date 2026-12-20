module

public import PeriodDeligneDimensionBound
public import PeriodDeligneUnpointedCover
public import PeriodDeligneIntrinsicFamilies

@[expose] public section

/-! # The intrinsic structures on every scheme fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveBase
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
class Curves : Prop where
  small : ∀x:Character K,Small (A.top x)
variable [IsSeparated A.p.left]
omit [Algebra.FiniteType ℂ K] in
theorem smooth [SmoothOfRelativeDimension 1 A.p.left] (i:∀x,AlgebraicGeometry.IsIntegral (A.top x).left) :
    Curves A := by
  refine ⟨fun x => ?_⟩
  have:=i x
  have : SmoothOfRelativeDimension 1 (A.top x).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left (specMap x).left))
  exact DeligneDimensionBound.integral (.inl (DeligneDimensionOne.smooth (A.top x)))

variable [Curves A]
abbrev mixed (k:ℕ) : A.MixedAt k := fun x =>
  DeligneCurves.relative (Curves.small (A:=A) x) (fiberMap A.p (specMap x) A.i) k
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
    (g:affine L⟶affine K) (x:Point (affine L))
omit [IsSeparated A.p.left] [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L] in
theorem small : Small (Schemes.fiber (pr₂ A.p g) x) :=
  DeligneDimensionBound.isomorphic (Curves.small (A:=A) (original g x)) (fiber A g x)
instance : Curves (restrict A g) := ⟨fun y => small A g (specMap y)⟩
instance : IsSeparated (restrict A g).p.left :=
  inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left g.left))
abbrev value (k:ℕ) : DeligneCanonical.Mixed (marking A g x) k := by
  let B := restrict A g
  have : IsSeparated (Schemes.fiber (pr₂ A.p g) x).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd B.p.left x.left))
  have : LocallyOfFiniteType (Schemes.fiber (pr₂ A.p g) x).hom := RelativeBetti.IntegralChains.of_closed (inclusion B.p x)
  have : CompactSpace (Schemes.fiber (pr₂ A.p g) x).left := RelativeBetti.IntegralChains.compact (inclusion B.p x)
  exact DeligneCurves.relative (small A g x) (fiberMap B.p x B.i) k

end SharpPeriods.DeligneCurveBase


end

/-! ## Base change gives exactly the original filtrations transported along the fiber isomorphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveBase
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
variable [IsSeparated A.p.left] [Curves A] {L:Type} [CommRing L] [Algebra ℂ L]
  [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:A.supports (range g.left)) (k:ℕ) (x:Point (affine L))
abbrev structureOn := A.mixed g h k (mixed A k)
theorem computes : structureOn A g h k x=value A g x k := by
  let B := DeligneFiberChange.maps A.p g A.i x _ (DeligneImages.same (DeligneRealizations.equality g) x)
  have a : (mixed A k (DeligneRealizations.original g x)).Maps (value A g x k) (A.transfer g k x).toLinearMap := by
    rw [Family.transfer,←DeligneStrata.compares]
    change Mixed.Maps _ _ (RelativeBetti.pull k (DeligneStrata.comparison _ _ _ _).hom)
    rw [show (DeligneStrata.comparison A.p A.i g x).hom=DeligneMarked.arrow (fiber A g x).hom B from
      DeligneFiberChange.computes ..]
    have : IsSeparated (Schemes.fiber (pr₂ A.p g) x).hom :=
      inferInstanceAs (IsSeparated (Limits.pullback.snd (restrict A g).p.left x.left))
    have : LocallyOfFiniteType (Schemes.fiber (pr₂ A.p g) x).hom :=
      RelativeBetti.IntegralChains.of_closed (inclusion (restrict A g).p x)
    have : CompactSpace (Schemes.fiber (pr₂ A.p g) x).left := RelativeBetti.IntegralChains.compact (inclusion (restrict A g).p x)
    exact DeligneCurves.natural (fiber A g x).hom (Curves.small (A:=A) (original g x)) (small A g x)
      (fiberMap A.p _ A.i) (fiberMap (pr₂ A.p g) x (pullMap A.p g A.i)) B k
  have b := DeligneTransport.comp _ (A.backwards g h k (mixed A k) x) a
  apply Mixed.independent
  · intro j y hy
    have t := b.weight j hy
    change A.transfer g k x ((A.transfer g k x).symm y) ∈ (value A g x k).W j at t
    exact (A.transfer g k x).apply_symm_apply y ▸ t
  intro j y hy
  have t := b.hodge j hy
  change A.transfer g k x ((A.transfer g k x).symm y) ∈ (value A g x k).F j at t
  exact (A.transfer g k x).apply_symm_apply y ▸ t


end SharpPeriods.DeligneCurveBase


end

/-! ## Morphisms of restricted pairs preserve the intrinsic filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveBase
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
omit [Algebra.FiniteType ℂ K] in
theorem maps {A B:Family K} [IsSeparated A.p.left] [Curves A] [IsSeparated B.p.left] [Curves B]
    (f:DeligneArrows.Map B A) (k:ℕ) :
    DeligneFamilyMap.Maps k f.arrow (mixed A k) (mixed B k) := by
  intro x
  rw [DeligneFamilyMap.field,f.computes]
  exact DeligneCurves.natural (f.point x) (Curves.small (A:=A) x) (Curves.small (A:=B) x)
    (fiberMap A.p _ A.i) (fiberMap B.p _ B.i) _ k

variable {A} {J L : Type} [CommRing J] [Algebra ℂ J] [Algebra.FiniteType ℂ J]
    [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    {B:Family J} [IsSeparated A.p.left] [Curves A] [IsSeparated B.p.left] [Curves B]
    {g:affine L⟶affine K} {q:affine L⟶affine J}
    (u:A.supports (range g.left)) (v:B.supports (range q.left)) (k:ℕ)
    (f:DeligneArrows.Map (restrict B q) (restrict A g))
theorem respects : DeligneDescentFlags.Maps (DeligneMarkedArrows.map u v k f) (structureOn A g u k) (structureOn B q v k) := by
  intro x
  erw [computes,computes]
  change (value A g x k).Maps (value B q x k) (RelativeBetti.pull k (f.arrow.pair x))
  rw [←spec_recover x]
  exact maps f k (algebraMapOf x)

end SharpPeriods.DeligneCurveBase


end

/-! ## The intrinsic comparison for families of singular curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveBase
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
def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    (A:Family K) [IsSeparated A.p.left] [Curves A] {L:Type} [CommRing L] [Algebra ℂ L]
    [Algebra.Smooth ℂ L] [Smooth (affine L).hom] (g:affine L⟶affine K) (h:A.supports (range g.left))
    (k:ℕ) (x:Point (affine L)),structureOn A g h k x=value A g x k
theorem verified : Claims := @computes
end SharpPeriods.DeligneCurveBase
