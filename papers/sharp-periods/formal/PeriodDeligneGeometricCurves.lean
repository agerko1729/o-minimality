module

public import PeriodDeligneIsotrivialPairs
public import PeriodDeligneCurvePeriods

@[expose] public section

/-! # Rebasing the intrinsic filtrations of the original algebraic pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometricCurves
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

open DeligneCurveLocalization (model SmallFibers ofBase descends)
open DeligneCurveSources (start length)
open IntrinsicFibers (Product)

open DeligneCurveStratification (Works Stratified Concludes)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneGeometry (Mixed)
open DeligneSystems (index Identifies)
variable [SmallFibers p]
local instance (x:Point S) : LocallyOfFiniteType (Schemes.fiber p x).hom:=
  RelativeBetti.IntegralChains.of_closed (inclusion p x)
local instance (x:Point S) : CompactSpace (Schemes.fiber p x).left:=
  RelativeBetti.IntegralChains.compact (inclusion p x)
local instance (x:Point S) : IsSeparated (Schemes.fiber p x).hom:=
  inferInstanceAs (IsSeparated (Limits.pullback.snd p.left x.left))

abbrev original (k:ℕ) (x:Point S) : Mixed (RelativeBetti.lattice (actual p i x) k) :=
  DeligneCurves.relative (SmallFibers.small (p:=p) x) (fiberMap p x i) k
variable {T:Space} [Smooth T.hom] [CompactSpace T.left] (a:T⟶S) (u:Supports p i (range a.left)) (k:ℕ) (x:Point T)
abbrev transfer:= (lin p i k a x).dualMap
theorem identification : (original p i k (along a x)).Maps (ofBase p i a u k x) (transfer p i a k x).toLinearMap := by
  let P:=change p i k a u
  let e:=Canonical.iso p a x
  have b:MapsTo (along e.hom) (DeligneRelativeCup.marks P x) (range (along (fiberMap p (along a x) i))) :=
    fun y v=>(Canonical.relative p i a x y).mp v
  have t:(transfer p i a k x).toLinearMap = RelativeBetti.pull k (DeligneMarked.arrow e.hom b):=by
    ext v c
    exact congrArg v (Canonical.rebase_eq p i a x k c)
  rw [t]
  exact DeligneCurves.natural (X:=Schemes.fiber p (along a x)) (Y:=Schemes.fiber P.p x) e.hom
    (SmallFibers.small (p:=p) _) (DeligneFiberSystems.Curves.small (P:=P) x)
    (fiberMap p _ i) (fiberMap P.p x P.i) b k

theorem flags (j:ℤ) :
    ((original p i k (along a x)).F j).map (transfer p i a k x).toLinearMap=(ofBase p i a u k x).F j ∧
    ((original p i k (along a x)).W j).map (transfer p i a k x).toLinearMap=(ofBase p i a u k x).W j :=
    (identification p i a u k x).identifies (transfer p i a k x).surjective j
end SharpPeriods.DeligneGeometricCurves


end

/-! ## A single admissible system identifies both intrinsic flags in every integer degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometricCurves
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

open DeligneCurveLocalization (model SmallFibers ofBase descends)
open DeligneCurveSources (start length)
open IntrinsicFibers (Product)

open DeligneCurveStratification (Works Stratified Concludes)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneGeometry (Mixed)
open DeligneSystems (index Identifies)
variable [SmallFibers p]
variable {T:Space} [Smooth T.hom] [CompactSpace T.left] (a:T⟶S) (u:Supports p i (range a.left)) (k:ℕ)
abbrev P:=change p i k a u
abbrev System := MixedFlags.System (P p i a u k) (length k) (index (start k))

def Geometric (Z:System p i a u k) := ∀x:Point T,∀j:ℤ,
  Z.G j x=((original p i k (along a x)).F j).map (transfer p i a k x).toLinearMap ∧
  SaitoDegree.original Z x j=((original p i k (along a x)).W j).map (transfer p i a k x).toLinearMap

def Certified := ∃Z:System p i a u k,Geometric p i a u k Z ∧
    ∀v (A:PerversePeriods.Realization (P p i a u k) v), MixedFlags.Accepted Z A ∧ BoundaryMixed.Both Z A
theorem certificate (s:Admissible (ofBase p i a u k) (start k) (length k)) : Certified p i a u k := by
  obtain ⟨Z,r,c⟩:=s
  refine ⟨Z,?_,c⟩
  intro x j
  have q:=flags p i a u k x j
  rw [r.2.1,DeligneSubquotient.original Z r x j]
  exact ⟨q.1.symm,q.2.symm⟩
def Output := ∃D:Partition S univ,∀T∈D.pieces,∃u:Supports p i T.support,∀k,Certified p i T.enter u k
theorem result (h:Concludes p i) : Output p i := by
  obtain ⟨_,b⟩:=h
  obtain ⟨D,r⟩:=b (selectable p i)
  refine ⟨D,fun U h=>?_⟩
  obtain ⟨⟨V,_,z,u,rfl,a⟩,_⟩:=r U h
  exact ⟨u,fun k=>certificate p i V.enter u k (a k)⟩

omit [SmallFibers p] in
theorem families [IsSeparated p.left] (t:Isotrivial p) : ∃(_:SmallFibers p),Output p i :=
  letI := DeligneIsotrivialPairs.small p t
  ⟨inferInstance,result p i (DeligneIsotrivialPairs.unconditional p i t)⟩

structure Claims : Prop where
  periods : DeligneCurvePeriods.Claims
  systems : ∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [IsSeparated p.left],Isotrivial p → ∃(_:SmallFibers p),Output p i
theorem verified:Claims:=⟨DeligneCurvePeriods.verified,@families⟩
end SharpPeriods.DeligneGeometricCurves
