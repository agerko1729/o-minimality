module

public import PeriodDeligneCurveQuotients

@[expose] public section

/-! # Only active source components are needed on any fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVariableSources
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneFamilyMap (Family field)
open DeligneRealizations (original)
open DeligneCurveBase (Curves structureOn)
open DeligneSystems (Admissible)
open DeligneArrows (Map)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
open DeligneMultipleModel (Presentation vanish)
open DeligneCurveSources (All start length)
open DeligneUnmarkedDescent (Cover)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneCurveLocalization (SmallFibers model)
open DeligneCurveQuotients (FiniteAway source cover proper)
open DeligneFixedCurves (Concludes)
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {ι:Type} {A:Family K} {B:ι→Family K}
variable {X:Space} {U:ι→Space} (f:∀a,U a⟶X) {M:DeligneMarked.Mark X}
abbrev Active (U:ι→Space):={a//Nonempty (Point (U a))}
abbrev sub (j:Active U):=f j.val
theorem active (c:∀i,IsClosedMap (along (f i))) (s:UniqueAway (joint f) M) : Ready (sub f) M where
  each i:=i.property
  closed i:=c i
  outside x h:=by
    obtain ⟨⟨i,y⟩,p,r⟩:=s x h
    refine ⟨⟨⟨i,⟨y⟩⟩,y⟩,p,?_⟩
    rintro ⟨⟨j,z⟩,t⟩ m
    have l:=r ⟨j,t⟩ m
    have e:j=i:=congrArg Sigma.fst l
    subst j
    exact congrArg _ (eq_of_heq (Sigma.mk.inj l).2)

variable (T:Presentation A B) [IsSeparated A.p.left] (x:Character K)
def Closed:=∀x i,IsClosedMap (along (T.f x i))
variable [Finite ι] [∀i,IsSeparated (B i).p.left]
omit [Algebra.FiniteType ℂ K] in
theorem detects (r:Closed T) (k:ℕ) (z:T.J.H (k+1) x)
    (e:∀i,field (k+1) (T.u i).arrow x z=0) : z=0 := by
  have t:=active (T.f x) (r x) (T.unique x)
  have a:=DeligneUnpointedCover.bijective (DeligneClosedSupports.immersion (fiberMap T.J.p _ T.J.i)) t k
  apply a.1
  rw [map_zero]
  funext i
  have u:=e i.val
  rw [field,Map.computes] at u
  exact vanish (T.f x i.val) ((T.u i.val).mapped (specMap x)) ((T.u i.val).marking x (T.equal i.val)) _ z u

end SharpPeriods.DeligneVariableSources


end

/-! ## Joint injectivity without a nonemptiness hypothesis -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVariableSources
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneFamilyMap (Family field)
open DeligneRealizations (original)
open DeligneCurveBase (Curves structureOn)
open DeligneSystems (Admissible)
open DeligneArrows (Map)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
open DeligneMultipleModel (Presentation vanish)
open DeligneCurveSources (All start length)
open DeligneUnmarkedDescent (Cover)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneCurveLocalization (SmallFibers model)
open DeligneCurveQuotients (FiniteAway source cover proper)
open DeligneFixedCurves (Concludes)
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {ι:Type} {A:Family K} {B:ι→Family K}
open DeligneCurveFamilyDescent (tests)
variable [Curves A] [∀i,Curves (B i)] [IsSeparated A.p.left] [∀i,IsSeparated (B i).p.left]
    (T:Presentation A B)
variable [Fintype ι] {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:T.J.supports (range g.left))
    (w:∀i,(B i).supports (range g.left)) (s:Closed T)
include s
theorem compatible (n:ℕ) :
    SaitoDiagrams.Tests (tests T g v w (n+1)) (structureOn T.J g v (n+1))
      (fun i => structureOn (B i) g (w i) (n+1)) := by
  refine ⟨fun x => le_bot_iff.mp ?_,fun i =>
    DeligneFamilyMap.maps g (w i) v _ _ (DeligneCurveBase.maps (T.u i) _)⟩
  intro z hz
  apply (Submodule.mem_bot _).mpr
  obtain ⟨t,rfl⟩:=(T.J.transfer g (n+1) x).surjective z
  have a:t=0:=detects T (original g x) s n t fun i => by
    apply ((B i).transfer g (n+1) x).injective
    have e:(tests T g v w (n+1) i).field x (T.J.transfer g (n+1) x t)=0:=(Submodule.mem_iInf _).mp hz i
    exact (DeligneFamilyMap.commutes g (w i) v (n+1) (T.u i).arrow x t).symm.trans
      (e.trans ((B i).transfer g (n+1) x).map_zero.symm)
  exact (congrArg (T.J.transfer g (n+1) x) a).trans (T.J.transfer g (n+1) x).map_zero



end SharpPeriods.DeligneVariableSources


end

/-! ## Pointwise detection and admissibility on the common refinement -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVariableSources
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneFamilyMap (Family field)
open DeligneRealizations (original)
open DeligneCurveBase (Curves structureOn)
open DeligneSystems (Admissible)
open DeligneArrows (Map)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
open DeligneMultipleModel (Presentation vanish)
open DeligneCurveSources (All start length)
open DeligneUnmarkedDescent (Cover)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneCurveLocalization (SmallFibers model)
open DeligneCurveQuotients (FiniteAway source cover proper)
open DeligneFixedCurves (Concludes)
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {ι:Type} {A:Family K} {B:ι→Family K}
open DeligneVaryingSingularities (pack assemble)
section
variable [Curves A] [IsSeparated A.p.left] {C:ι→Family K}
    [∀i,Curves (C i)] [∀i,IsSeparated (C i).p.left] (T:Presentation A C)
    [Fintype ι] {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:T.J.supports (range g.left))
    (w:∀i,(C i).supports (range g.left)) (s:Closed T)
include v s in
theorem transfer (n d l:ℕ) (r:∀i,Admissible (structureOn (C i) g (w i) (n+1)) d l) :
    Admissible (structureOn A g h (n+1)) d l := by
  let b:=compatible T g v w s n
  have t:Admissible (structureOn T.J g v (n+1)) d l:=b.admissible r
  let f:=T.insert.arrow
  exact DeligneOpenCurveSystems.projects (DeligneFamilyMap.arrow g h v (n+1) f)
    (DeligneFamilyMap.maps g h v (n+1) f (DeligneCurveBase.maps T.insert _))
    (DeligneFamilyMap.onto g h v (n+1) f (fun x => T.onto x n)) t

include v s in
theorem pass (r:∀i,All (C i) g (w i)) : All A g h := by
  rintro (_ | k)
  · exact (DeligneCurveVariationRange.zero A g h).2
  exact transfer T g h v w s k _ _ (fun i=>r i (k+1))

end
variable [Curves A] [IsSeparated A.p.left]
variable [Finite ι] {C:ι→Family K} [∀j,Curves (C j)] [∀j,IsSeparated (C j).p.left]
    (T:Presentation A C) (r:Closed T)
include r in
theorem family (s:∀j,DeligneCurveStratification.Concludes (C j).p (C j).i) : Concludes A:=by
  let:=Fintype.ofFinite ι
  refine ⟨inferInstance,inferInstance,?_⟩
  intro H k
  let B:=fun i=>pack (C i)
  have d:DeligneJointCurveStrata.Good B:=s
  obtain ⟨D,g⟩:=DeligneJointCurveStrata.joint B d ((selectable A.p A.i).both ((selectable T.J.p T.J.i).both k))
  refine ⟨D,fun U h=>?_⟩
  obtain ⟨⟨V,b,m,rfl,z⟩,u,v,t⟩:=g U h
  choose w a using fun j=>assemble (C j) (z j (Finset.mem_univ j))
  exact ⟨⟨V,b,m,u,rfl,pass T V.enter u v w r a⟩,t⟩

end SharpPeriods.DeligneVariableSources


end

/-! ## The active components of a proper geometric cover -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVariableSources
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneFamilyMap (Family field)
open DeligneRealizations (original)
open DeligneCurveBase (Curves structureOn)
open DeligneSystems (Admissible)
open DeligneArrows (Map)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
open DeligneMultipleModel (Presentation vanish)
open DeligneCurveSources (All start length)
open DeligneUnmarkedDescent (Cover)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneCurveLocalization (SmallFibers model)
open DeligneCurveQuotients (FiniteAway source cover proper)
open DeligneFixedCurves (Concludes)
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {ι:Type} {A:Family K} {B:ι→Family K}
variable [Curves A] [IsSeparated A.p.left]
variable [Finite ι] {C:ι→Family K} (T:Cover A C)
    [∀i,IsProper (T.f i).left] [∀i,IsSeparated (C i).p.left]
    (e:∀i,Isotrivial (C i).p)
include T e in
theorem covered : Concludes A:=by
  have b i:=DeligneIsotrivialPairs.small _ (e i)
  have c i:Curves (T.source i):=⟨fun x=>(b i).small (specMap x)⟩
  have m i:IsSeparated (T.source i).p.left:=inferInstanceAs (IsSeparated (C i).p.left)
  have r:Closed T.presentation:=by
    intro x i
    have : IsProper (T.presentation.u i).f.left:=inferInstanceAs (IsProper (T.f i).left)
    have : IsProper (T.presentation.f x i).left:=MorphismProperty.of_isPullback (P:=@IsProper)
      (DeligneOpenFamilies.cartesian (T.presentation.u i) x).flip inferInstance
    exact (RelativeBetti.BaseChange.Ultra.proper (T.presentation.f x i)).isClosedMap
  exact family T.presentation r (fun i=>DeligneIsotrivialPairs.unconditional (T.source i).p (T.source i).i (e i))


end SharpPeriods.DeligneVariableSources


end

/-! ## Admissible relative cohomology for varying proper source families -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVariableSources
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneFamilyMap (Family field)
open DeligneRealizations (original)
open DeligneCurveBase (Curves structureOn)
open DeligneSystems (Admissible)
open DeligneArrows (Map)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
open DeligneMultipleModel (Presentation vanish)
open DeligneCurveSources (All start length)
open DeligneUnmarkedDescent (Cover)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneCurveLocalization (SmallFibers model)
open DeligneCurveQuotients (FiniteAway source cover proper)
open DeligneFixedCurves (Concludes)
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {ι:Type} {A:Family K} {B:ι→Family K}
variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    (g:affine K⟶S) {U:ι→Space} (f:∀a,U a⟶X) {Z:Space} (j:Z⟶X)
    [IsClosedImmersion j.left] [∀a,LocallyOfFiniteType (U a).hom] [∀a,CompactSpace (U a).left]
open DeligneCurveStratification (Works)
variable [SmallFibers p] [Finite ι] [∀a,IsProper (f a).left]
    (r:FiniteAway p i j) (h:UniqueAway (joint f) (range (along i)∪range (along j)))
    (d:∀a,Isotrivial (f a≫p))
include d r h
theorem affine_result : DeligneFixedCurves.Concludes (model p i g) := by
  let T:=cover p i g f j r h
  have m (a:ι) : IsProper (T.f a).left:=proper p (f a) g
  have v (a:ι) : IsSeparated (source p g f a).p.left:=by
    have : IsSeparated (f a≫p).left:=inferInstanceAs (IsSeparated ((f a).left≫p.left))
    exact inferInstanceAs (IsSeparated (Limits.pullback.snd (f a≫p).left g.left))
  exact covered T (fun a=>DeligneIsotrivialPairs.pullback _ (d a) g)

theorem stratified : DeligneCurveStratification.Concludes p i := by
  have t:Generic (Works p i) (Supports p i):=fun V a=>DeligneCurveStratification.lift p i V a
    (affine_result p i V.enter f j r h d)
  refine ⟨inferInstance,?_⟩
  intro H u
  obtain ⟨D,v⟩:=t.partition (selectable p i) ⊤ u
  exact ⟨D,fun T s=>⟨(v T s).1,(v T s).2.2⟩⟩

omit d r h
def Claims:=∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {ι:Type} {U:ι→Space} (f:∀a,U a⟶X) {Z:Space} (j:Z⟶X)
    [IsClosedImmersion j.left] [∀a,LocallyOfFiniteType (U a).hom] [∀a,CompactSpace (U a).left]
    [SmallFibers p] [Finite ι] [∀a,IsProper (f a).left],
    FiniteAway p i j → UniqueAway (joint f) (range (along i)∪range (along j)) →
    (∀a,Isotrivial (f a≫p)) →
    DeligneCurveStratification.Concludes p i ∧ DeligneGeometricCurves.Output p i
theorem verified:Claims:=by
  intro _ _ _ _ _ _ _ p i _ _ _ f _ j _ _ _ _ _ _ r h d
  have e:=stratified p i f j r h d
  exact ⟨e,DeligneGeometricCurves.result p i e⟩
end SharpPeriods.DeligneVariableSources
