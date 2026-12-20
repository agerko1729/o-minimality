module

public import PeriodDeligneCurveMultisections

@[expose] public section

/-! # From pointwise witnesses on algebraic bases to a uniform smooth stratification -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurvePointTests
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

variable [SmallFibers p]
open DeligneCurveStratification (Works Stratified Concludes)
open DeligneCurveTransfer (Ready ascending descending)
open DeligneMultisections (over_generic)

open DeligneCurveMultisections (center Prepared Tests)
def Above (x:S.left):=∃ (R:Type) (_:CommRing R) (_:Algebra ℂ R) (_:Algebra.FiniteType ℂ R)
    (_:Smooth (affine R).hom) (f:affine R⟶S),x∈range f.left ∧ Ready p i f
theorem point (s:Concludes p i) (x:S.left) : Above p i x:=by
  obtain ⟨_,d⟩:=s
  obtain ⟨D,t⟩:=d (selectable p i)
  obtain ⟨U,v,a⟩:=D.covers x (mem_univ _)
  obtain ⟨⟨V,_,b,u,rfl,z⟩,_⟩:=t U v
  exact ⟨V.R,inferInstance,inferInstance,inferInstance,b,V.enter,a,u,z⟩

variable (V:Site S)
theorem from_point (a:Above p i (V.enter.left (center V))) :
    ∃(b:V.R) (_:b≠0) (_:Algebra.IsStandardSmooth ℂ (Away b)) (_:Smooth (affine (Away b)).hom),
    Ready p i (principal b≫V.enter) := by
  obtain ⟨R,_,_,_,_,f,⟨v,h⟩,w⟩:=a
  let B:=Hypercover.FiniteSpace.fiber (X:=⟨affine R⟩) (Y:=⟨V.space⟩) (Z:=⟨S⟩) f V.enter
  have : LocallyOfFiniteType (pull f V.enter).hom:=B.finite
  have : CompactSpace (pull f V.enter).left:=B.compact
  obtain ⟨z,_,t⟩:=Scheme.Pullback.exists_preimage_pullback v (show V.space.left from center V) h
  obtain ⟨C⟩:=DeligneMarkedSites.sites (pull f V.enter)
  obtain ⟨j,y,s⟩:=C.cover z
  let r:=(C.site j).enter≫pr₂ f V.enter
  let q:=(C.site j).enter≫pr₁ f V.enter
  obtain ⟨D⟩:=over_generic r ⟨y,(congrArg (pr₂ f V.enter).left s).trans t⟩
  have e:q≫f=r≫V.enter:=by dsimp only [q,r];rw [Category.assoc,Category.assoc,IntrinsicFibers.condition]
  have u:=ascending p i f (D.up≫q) w
  rw [Category.assoc,e,←Category.assoc,D.square,Category.assoc] at u
  exact ⟨D.r,D.pos,D.standard,D.smooth,descending p i (principal D.r≫V.enter) D.down D.onto u⟩

theorem complete (a:∀x,Above p i x) : Concludes p i:=by
  have t:Generic (Works p i) (Supports p i) := by
    intro V _
    obtain ⟨r,s,c,h,u,w⟩:=from_point p i V (a _)
    let W:=V.shrink r s
    exact ⟨@Site.piece _ W h,⟨W,c,h,u,rfl,w⟩,V.shrink_open r s⟩
  refine ⟨inferInstance,?_⟩
  intro H u
  obtain ⟨D,w⟩:=t.partition (selectable p i) ⊤ u
  exact ⟨D,fun T v=>⟨(w T v).1,(w T v).2.2⟩⟩
theorem criterion : Concludes p i ↔ ∀x,Above p i x:=⟨point p i,complete p i⟩

def Claims:=∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [SmallFibers p], Concludes p i ↔ ∀x,Above p i x
theorem verified:Claims:=@criterion
end SharpPeriods.DeligneCurvePointTests
