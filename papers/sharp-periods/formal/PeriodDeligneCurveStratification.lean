module

public import PeriodDeligneCurveLocalization

@[expose] public section

/-! # Intrinsic systems descend through a dense locally closed refinement -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveStratification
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
section
omit [LocallyOfFiniteType S.hom] [CompactSpace S.left]
variable (V:Site S) (W:Site V.space)
def nest : Site S where
  R:=W.R
  enter:=W.enter≫V.enter
  imm:=inferInstanceAs (IsImmersion (W.enter.left≫V.enter.left))
theorem relative (a:IsOpen W.support) : ∃U,IsOpen U ∧ (nest V W).support=U∩V.support:=by
  obtain ⟨U,hU,e⟩:=V.enter.left.isEmbedding.isInducing.isOpen_iff.mp a
  refine ⟨U,hU,?_⟩
  change range (W.enter≫V.enter).left=_
  rw [range_comp_left,show range W.enter.left=V.enter.left ⁻¹' U from e.symm,image_preimage_eq_inter_range]
  rfl
theorem generic_piece (D:Partition V.space univ) : ∃T∈D.pieces,IsOpen T.support := by
  have : IrreducibleSpace V.space.left:=inferInstanceAs (IrreducibleSpace (PrimeSpectrum V.R))
  obtain ⟨T,r,t⟩:=D.covers (genericPoint V.space.left) (mem_univ _)
  obtain ⟨U,Z,a,b,e⟩:=T.locallyClosed
  have s:Z=univ:=eq_univ_of_forall fun x=>(genericPoint_specializes x).mem_closed b (e.subset t).2
  exact ⟨T,r,by rwa [e,s,inter_univ]⟩
end

variable [SmallFibers p]
def Works (W:Piece S):=∃ (V:Site S) (_:Algebra.IsStandardSmooth ℂ V.R)
    (a:Smooth V.space.hom) (u:Supports p i V.support), @Site.piece _ V a=W ∧
    ∀k,Admissible (ofBase p i V.enter u k) (start k) (length k)
def Stratified (H:Set S.left→Prop):=∃D:Partition S univ,∀T∈D.pieces,Works p i T ∧ H T.support
theorem lift (V:Site S) (a:Supports p i V.support) (d:DeligneFixedCurves.Concludes (model p i V.enter)) :
    ∃T:Piece S,Works p i T ∧ ∃U,IsOpen U ∧ T.support=U∩V.support:=by
  obtain ⟨_,_,t⟩:=d
  let A:=model p i V.enter
  obtain ⟨D,w⟩:=t (selectable A.p A.i)
  obtain ⟨T,r,s⟩:=generic_piece V D
  obtain ⟨⟨W,m,b,h,rfl,f⟩,_⟩:=w T r
  obtain ⟨U,u,e⟩:=relative V W s
  let Q:=nest V W
  have q:Supports p i Q.support:=a.mono (preimage_mono (e.subset.trans inter_subset_right))
  refine ⟨@Site.piece _ Q b,⟨Q,m,b,q,rfl,?_⟩,U,u,e⟩
  exact fun k=>descends p i V.enter W.enter q h k (f k)

end SharpPeriods.DeligneCurveStratification


end

/-! ## Stratification of fixed curves on arbitrary complex algebraic bases -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveStratification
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
def Trivial (V:Site S):=∃(Z:Space) (_:LocallyOfFiniteType Z.hom) (_:CompactSpace Z.left)
    (_:IsSeparated Z.hom) (_:Small Z),Nonempty (Product (pr₂ p V.enter) Z)
def Locally:=∀V:Site S,∃W:Site S,Trivial p W ∧ ∃U,IsOpen U ∧ W.support=U∩V.support
theorem generic [SmallFibers p] (t:Locally p) : Generic (Works p i) (Supports p i) := by
  intro V u
  obtain ⟨W,⟨Z,_,_,_,s,⟨f⟩⟩,U,hU,eU⟩:=t V
  have a:Supports p i W.support:=u.mono (preimage_mono (eU.subset.trans inter_subset_right))
  have e:=DeligneFixedCurves.unconditional (A:=model p i W.enter) f s
  obtain ⟨T,j,R,hR,eR⟩:=lift p i W a e
  exact ⟨T,j,R∩U,hR.inter hU,by rw [eR,eU,inter_assoc]⟩

theorem locally [SmallFibers p] (t:Locally p) {H:Set S.left→Prop} (h:Selectable H) : Stratified p i H := by
  obtain ⟨D,s⟩:=(generic p i t).partition (selectable p i) ⊤ h
  exact ⟨D,fun T v=>⟨(s T v).1,(s T v).2.2⟩⟩

variable {Z:Space} [LocallyOfFiniteType Z.hom] [CompactSpace Z.left] [IsSeparated Z.hom]
    (d:Product p Z) (s:Small Z)
omit [LocallyOfFiniteType S.hom] [CompactSpace S.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType Z.hom] [CompactSpace Z.left] in
include d s in
theorem fibers : SmallFibers p where
  separated:=by
    have : IsSeparated (ProjectiveMotion.base S Z).left:=inferInstanceAs (IsSeparated (Limits.pullback.fst S.hom Z.hom))
    have : IsIso d.iso.hom.left:=inferInstance
    rw [←d.first]
    exact inferInstanceAs (IsSeparated (d.iso.hom.left≫(ProjectiveMotion.base S Z).left))
  small x:=DeligneDimensionBound.isomorphic s (d.fiberIso x)

def Concludes := ∃(_:SmallFibers p),∀{H:Set S.left→Prop},Selectable H → Stratified p i H
include d s in
theorem unconditional : Concludes p i := by
  have e:=fibers p d s
  refine ⟨e,?_⟩
  have b:Locally p:=fun V=>⟨V,⟨Z,inferInstance,inferInstance,inferInstance,s,⟨d.pull V.enter⟩⟩,
    univ,isOpen_univ,(univ_inter _).symm⟩
  intro H a
  exact locally p i b a

def Claims:=∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {Z:Space} [LocallyOfFiniteType Z.hom] [CompactSpace Z.left] [IsSeparated Z.hom],
    Product p Z → Small Z → Concludes p i
theorem verified : Claims:=@unconditional
end SharpPeriods.DeligneCurveStratification
