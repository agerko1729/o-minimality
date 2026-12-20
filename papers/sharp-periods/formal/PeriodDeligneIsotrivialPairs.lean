module

public import PeriodDeligneCurveMultisections

@[expose] public section

/-! # Isotriviality with varying models on algebraic base changes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIsotrivialPairs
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
open DeligneCurveMultisections (center Prepared)
variable {T:Space}
def ProductCurve := ∃ (Z:Space) (_:LocallyOfFiniteType Z.hom) (_:CompactSpace Z.left)
    (_:IsSeparated Z.hom) (_:Small Z),Nonempty (Product p Z)
def Reaches (x:S.left):=∃ (T:Space) (_:LocallyOfFiniteType T.hom) (_:CompactSpace T.left)
    (f:T⟶S),x∈range f.left ∧ ProductCurve (pr₂ p f)
def Isotrivial:=∀x,Reaches p x

omit [CompactSpace S.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left] in
theorem small [IsSeparated p.left] (u:Isotrivial p) : SmallFibers p:=by
  refine ⟨inferInstance,fun x=>?_⟩
  obtain ⟨T,_,_,f,⟨v,h⟩,Z,_,_,_,s,⟨d⟩⟩:=u (origin x)
  obtain ⟨y,_,rfl⟩ := (OrderedMarks.image f x isClosed_univ).mp ⟨v,mem_univ _,h⟩
  exact DeligneDimensionBound.isomorphic s ((Canonical.iso p f y).symm.trans (d.fiberIso y))

theorem reaches [SmallFibers p] (V:Site S) (a:Supports p i V.support)
    (u:Reaches p (V.enter.left (center V))) : Prepared p i V := by
  obtain ⟨T,_,_,f,⟨v,h⟩,Z,_,_,_,s,⟨d⟩⟩:=u
  let B:=Hypercover.FiniteSpace.fiber (X:=⟨T⟩) (Y:=⟨V.space⟩) (Z:=⟨S⟩) f V.enter
  have : LocallyOfFiniteType (pull f V.enter).hom:=B.finite
  have : CompactSpace (pull f V.enter).left:=B.compact
  obtain ⟨z,_,t⟩:=Scheme.Pullback.exists_preimage_pullback v (show V.space.left from center V) h
  obtain ⟨C⟩:=DeligneMarkedSites.sites (pull f V.enter)
  obtain ⟨j,y,w⟩:=C.cover z
  let R:=C.site j
  let r:=R.enter≫pr₂ f V.enter
  let q:=R.enter≫pr₁ f V.enter
  have b:center V∈range r.left:=⟨y,(congrArg (pr₂ f V.enter).left w).trans t⟩
  have e:q≫f=r≫V.enter:=by dsimp only [q,r];rw [Category.assoc,Category.assoc,IntrinsicFibers.condition]
  let D:Product (model p i (r≫V.enter)).p Z:=
    (IsotrivialCurves.square p f).reindex (IsotrivialCurves.square p (r≫V.enter)) q e d
  exact DeligneCurveMultisections.prepare p i V a r b (DeligneFixedCurves.unconditional D s)

theorem unconditional [IsSeparated p.left] (u:Isotrivial p) : Concludes p i := by
  have b:=small p u
  refine ⟨b,?_⟩
  intro H t
  exact DeligneCurveMultisections.stratified p i (fun V v=>reaches p i V v (u _)) t

end SharpPeriods.DeligneIsotrivialPairs


end

/-! ## Product covers of singular and nonproper curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIsotrivialPairs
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
open DeligneCurveMultisections (center Prepared)
variable {T:Space}
omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] in
theorem projective (u:IsotrivialCurves.Local p) : Isotrivial p := by
  intro x
  obtain ⟨T,f,_,_,h,Z,_,_,_,d⟩:=u x
  have : LocallyOfFiniteType T.hom:=by rw [←f.w];infer_instance
  have : CompactSpace T.left:=QuasiCompact.compactSpace_of_compactSpace f.left
  have : IsProper Z.hom:=PureIntrinsic.proper Z
  have : CompactSpace Z.left:=QuasiCompact.compactSpace_of_compactSpace Z.hom
  exact ⟨T,inferInstance,inferInstance,f,h,Z,inferInstance,inferInstance,inferInstance,
    DeligneDimensionBound.integral (.inl (DeligneDimensionOne.smooth Z)),d⟩

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] in
theorem pullback (u:Isotrivial p) [LocallyOfFiniteType T.hom] [CompactSpace T.left] (q:T⟶S) :
    Isotrivial (pr₂ p q):=by
  intro x
  obtain ⟨Y,_,_,f,⟨y,h⟩,Z,_,_,_,s,⟨d⟩⟩:=u (q.left x)
  let B:=Hypercover.FiniteSpace.fiber (X:=⟨Y⟩) (Y:=⟨T⟩) (Z:=⟨S⟩) f q
  obtain ⟨v,_,t⟩:=Scheme.Pullback.exists_preimage_pullback y x h
  let D:=(IsotrivialCurves.square p q).paste (IsotrivialCurves.square (pr₂ p q) (pr₂ f q))
  exact ⟨B.obj,B.finite,B.compact,pr₂ f q,⟨v,t⟩,Z,inferInstance,inferInstance,inferInstance,s,
    ⟨(IsotrivialCurves.square p f).reindex D (pr₁ f q) (IntrinsicFibers.condition f q) d⟩⟩

def Claims := ∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [IsSeparated p.left], Isotrivial p → Concludes p i
theorem verified : Claims:=@unconditional
end SharpPeriods.DeligneIsotrivialPairs
