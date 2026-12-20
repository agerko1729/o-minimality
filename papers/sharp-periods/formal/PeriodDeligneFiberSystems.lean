module

public import PeriodDeligneProductSheets
public import PeriodDeligneMarkedOpenLimits

@[expose] public section

/-! # Intrinsic mixed structures on every curve fiber and their Cartesian comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberSystems
open CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point along fiber inclusion fiberMap)
open DeligneMarked (Mark arrow)
open DeligneStrata (Structure)
open DeligneCurveDimension (Small curves)
open IntrinsicFibers (Product)
open PurePunctured (Compactification)
open DeligneRelativeCup (marks)
open DeligneSystems (Admissible)
open scoped Schemes Topology
variable {S T X Y : Space} [Smooth S.hom] (P:Pair S)
class Curves : Prop where
  sep : IsSeparated P.p.left
  small : ∀x:Point S,Small (fiber P.p x)
attribute [instance] Curves.sep
instance finite (x:Point S) : LocallyOfFiniteType (fiber P.p x).hom:=RelativeBetti.IntegralChains.of_closed (inclusion P.p x)
instance compact (x:Point S) : CompactSpace (fiber P.p x).left:=RelativeBetti.IntegralChains.compact (inclusion P.p x)
instance separated [Curves P] (x:Point S) : IsSeparated (fiber P.p x).hom:=
  inferInstanceAs (IsSeparated (Limits.pullback.snd P.p.left x.left))
abbrev system [Curves P] : Structure P :=
  fun x=>DeligneCurves.relative (Curves.small (P:=P) x) (fiberMap P.p x P.i) P.degree
variable [Smooth T.hom] (g:T⟶S) [LocallyOfFiniteType (Schemes.pull P.p g).hom]
    [CompactSpace (Schemes.pull P.p g).left] (h:MixedInverseImage.Stable P g) [Curves P]
local notation "Q" => MixedInverseImage.change P g h
local notation "C" => MixedInverseImage.matching P g h
instance : Curves Q where
  sep:=inferInstanceAs (IsSeparated (Limits.pullback.snd P.p.left g.left))
  small x:=DeligneDimensionBound.isomorphic (Curves.small (P:=P) _) (Schemes.Canonical.iso P.p g x)
theorem compatible : SaitoDescent.Maps C (system P) (system Q) := by
  intro x
  let e:=Schemes.Canonical.iso P.p g x
  have v:MapsTo (along e.hom) (marks Q x) (marks P (along g x)):=
    fun y a=>(Schemes.Canonical.relative P.p P.i g x y).mp a
  have r:(MixedInverseImage.base C x).symm.toLinearMap=RelativeBetti.pull P.degree (arrow e.hom v):=by
    ext a b
    exact congrArg a (Schemes.Canonical.rebase_eq P.p P.i g x P.degree b)
  rw [r]
  exact DeligneCurves.natural (X:=fiber P.p _) (Y:=fiber (Q).p x) e.hom
    (Curves.small (P:=P) _) (Curves.small (P:=Q) x) (fiberMap P.p _ P.i) (fiberMap (Q).p x (Q).i) v P.degree

theorem descent [Etale g.left] [IsProper g.left] (r:Function.Surjective g.left) {d l:ℕ}
    (u:Admissible (system Q) d l) : Admissible (system P) d l :=
  (compatible P g h).trace r (MixedInverseImage.canonical P g h 0 0).1.rational u

end SharpPeriods.DeligneFiberSystems


end

/-! ## Agreement with the intrinsic structures on the original fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberSystems
open CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point along fiber inclusion fiberMap)
open DeligneMarked (Mark arrow)
open DeligneStrata (Structure)
open DeligneCurveDimension (Small curves)
open IntrinsicFibers (Product)
open PurePunctured (Compactification)
open DeligneRelativeCup (marks)
open DeligneSystems (Admissible)
open scoped Schemes Topology
variable {S T X Y : Space} [Smooth S.hom] (P:Pair S)
open DeligneFamilyMap (Family)
open Schemes (affine)
variable {K L:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (A:Family K) [DeligneCurveBase.Curves A] [IsSeparated A.p.left]
    (g:affine L⟶affine K) (u:A.supports (range g.left)) (k:ℕ)
instance : Curves (A.into g u k) where
  sep:=inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left g.left))
  small x:=DeligneCurveBase.small A g x
theorem computes : DeligneCurveBase.structureOn A g u k=system (A.into g u k):=
  funext (DeligneCurveBase.computes A g u k)

def Claims:=∀{S T:Space} [Smooth S.hom] [Smooth T.hom] (P:Pair S) [Curves P]
    (f:T⟶S) [LocallyOfFiniteType (Schemes.pull P.p f).hom] [CompactSpace (Schemes.pull P.p f).left]
    (h:MixedInverseImage.Stable P f),
  SaitoDescent.Maps (MixedInverseImage.matching P f h) (system P) (system (MixedInverseImage.change P f h)) ∧
  ∀[Etale f.left] [IsProper f.left],Function.Surjective f.left → ∀ d l,
    Admissible (system (MixedInverseImage.change P f h)) d l → Admissible (system P) d l
theorem verified:Claims:=by
  intro S T _ _ A _ f _ _ h
  refine ⟨compatible A f h,?_⟩
  intro _ _ r _ _
  exact descent A f h r
end SharpPeriods.DeligneFiberSystems
