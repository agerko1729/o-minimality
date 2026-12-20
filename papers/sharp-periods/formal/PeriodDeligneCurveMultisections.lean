module

public import PeriodDeligneMultisections
public import PeriodDeligneCurveTransfer

@[expose] public section

/-! # A single dominant algebraic test suffices on each integral affine site -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveMultisections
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
variable (V:Site S)
abbrev center:PrimeSpectrum V.R:=⟨⊥,inferInstance⟩
def Prepared:=∃(R:Type) (_:CommRing R) (_:Algebra ℂ R) (_:Algebra.FiniteType ℂ R)
    (_:Smooth (affine R).hom) (f:affine R⟶V.space),
    center V∈range f.left ∧ Ready p i (f≫V.enter)
theorem spread (t:Prepared p i V) :
    ∃T:Piece S,Works p i T ∧ ∃U,IsOpen U ∧ T.support=U∩V.support:=by
  obtain ⟨R,_,_,_,_,f,s,h⟩:=t
  obtain ⟨A⟩:=over_generic f s
  let W:=V.shrink A.r A.pos
  have q:=ascending p i (f≫V.enter) A.up h
  rw [←Category.assoc,A.square,Category.assoc] at q
  obtain ⟨u,z⟩:=descending p i (principal A.r≫V.enter) A.down A.onto q
  obtain ⟨U,k,t⟩:=V.shrink_open A.r A.pos
  exact ⟨@Site.piece _ W A.smooth,⟨W,A.standard,A.smooth,u,rfl,z⟩,U,k,t⟩

theorem prepare (a:Supports p i V.support) (f:affine K⟶V.space) (t:center V∈range f.left)
    (b:DeligneFixedCurves.Concludes (model p i (f≫V.enter))) : Prepared p i V:=by
  obtain ⟨_,_,w⟩:=b
  let A:=model p i (f≫V.enter)
  obtain ⟨D,e⟩:=w (selectable A.p A.i)
  obtain ⟨x,r⟩:=t
  obtain ⟨T,k,u⟩:=D.covers x (mem_univ _)
  obtain ⟨⟨W,m,c,h,rfl,j⟩,_⟩:=e T k
  obtain ⟨y,l⟩:=u
  let v:=W.enter≫f
  have s:center V∈range v.left:=⟨y,(congrArg f.left l).trans r⟩
  refine ⟨W.R,inferInstance,inferInstance,inferInstance,c,v,s,?_⟩
  change Ready p i ((W.enter≫f)≫V.enter)
  rw [Category.assoc]
  have u':Supports p i (range (W.enter≫f≫V.enter).left):=
    a.mono (preimage_mono (by rw [←Category.assoc,range_comp_left];exact image_subset_range ..))
  exact ⟨u',fun k=>descends p i (f≫V.enter) W.enter u' h k (j k)⟩

end SharpPeriods.DeligneCurveMultisections


end

/-! ## Admissible variations descend from independent dominant charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveMultisections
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
variable (V:Site S)
def Tests:=∀V:Site S,Supports p i V.support → Prepared p i V
theorem stratified (u:Tests p i) {H:Set S.left→Prop} (a:Selectable H) : Stratified p i H:=by
  have g:Generic (Works p i) (Supports p i):=fun V k=>spread p i V (u V k)
  obtain ⟨D,s⟩:=g.partition (selectable p i) ⊤ a
  exact ⟨D,fun T v=>⟨(s T v).1,(s T v).2.2⟩⟩

def Claims:=∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [SmallFibers p],Tests p i → ∀{H:Set S.left→Prop},Selectable H → Stratified p i H
theorem verified:Claims:=@stratified
end SharpPeriods.DeligneCurveMultisections
