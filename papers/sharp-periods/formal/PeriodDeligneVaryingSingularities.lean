module

public import PeriodDeligneJointCurveStrata

@[expose] public section

/-! # Detection on auxiliary singular curve families -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVaryingSingularities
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

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)


open DeligneIntegralMarks (Integral)
open DeligneMultipleMarks (Reduced)
open DeligneOpenCurveSystems (reduced)

open DeligneCurveSources (Source All start length)

open DeligneCurveLocalization (SmallFibers ofBase)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneFixedCurves (Concludes Stratified)
variable [Curves A] [IsSeparated A.p.left]
variable (A)
omit [Algebra.FiniteType ℂ K] in
theorem bounded : SmallFibers A.p :=
  ⟨inferInstance,fun x => by rw [←spec_recover x];exact Curves.small (A:=A) (algebraMapOf x)⟩
def pack : DeligneJointCurveStrata.Pair (affine K) where
  X:=A.X
  Y:=A.Y
  i:=A.i
  p:=A.p
  small:=bounded A
theorem assemble {V:Site (affine K)} [Algebra.IsStandardSmooth ℂ V.R] [Smooth V.space.hom]
    (t:DeligneCurveTransfer.Ready (pack A).p (pack A).i V.enter) :
    ∃u:A.supports V.support,All A V.enter u:=by
  obtain ⟨u,a⟩:=t
  change A.supports (range V.enter.left) at u
  refine ⟨u,fun k=>?_⟩
  rw [DeligneFiberSystems.computes A V.enter u k]
  exact a k

variable {A} [Finite ι] {C:ι→Family K} [∀j,Curves (C j)] [∀j,IsSeparated (C j).p.left]
    (T:Presentation A C) (r:∀x,Ready (T.f x) (T.J.mark x))
include r in
theorem transfer (s:∀j,DeligneCurveStratification.Concludes (C j).p (C j).i) : Concludes A:=by
  let:=Fintype.ofFinite ι
  refine ⟨inferInstance,inferInstance,?_⟩
  intro H k
  let B:=fun i=>pack (C i)
  have d:DeligneJointCurveStrata.Good B:=s
  obtain ⟨D,g⟩:=DeligneJointCurveStrata.joint B d ((selectable A.p A.i).both ((selectable T.J.p T.J.i).both k))
  refine ⟨D,fun U h=>?_⟩
  obtain ⟨⟨V,b,m,rfl,z⟩,u,v,t⟩:=g U h
  choose w a using fun j=>assemble (C j) (z j (Finset.mem_univ j))
  exact ⟨⟨V,b,m,u,rfl,DeligneFixedCurves.pass T V.enter u v w r a⟩,t⟩

end SharpPeriods.DeligneVaryingSingularities


end

/-! ## Varying identifications on isotrivial source curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVaryingSingularities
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

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)


open DeligneIntegralMarks (Integral)
open DeligneMultipleMarks (Reduced)
open DeligneOpenCurveSystems (reduced)

open DeligneCurveSources (Source All start length)

open DeligneCurveLocalization (SmallFibers ofBase)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneFixedCurves (Concludes Stratified)
variable [Curves A] [IsSeparated A.p.left]
variable [Finite ι] {C:ι→Family K} (T:Cover A C)
    [∀i,IsProper (T.f i).left] [∀i,IsSeparated (C i).p.left]
    (e:∀i,Isotrivial (C i).p) (v:∀i x,Nonempty (Point ((C i).top x)))
include T e v in
theorem covered : Concludes A:=by
  have b i:=DeligneIsotrivialPairs.small _ (e i)
  have c i:Curves (T.source i):=⟨fun x=>(b i).small (specMap x)⟩
  have m i:IsSeparated (T.source i).p.left:=inferInstanceAs (IsSeparated (C i).p.left)
  have r (x:Character K): Ready (T.presentation.f x) (T.presentation.J.mark x):=by
    refine ⟨fun i=>v i x,fun i=>?_,T.presentation.unique x⟩
    have : IsProper (T.presentation.u i).f.left:=inferInstanceAs (IsProper (T.f i).left)
    have : IsProper (T.presentation.f x i).left:=MorphismProperty.of_isPullback (P:=@IsProper)
      (DeligneOpenFamilies.cartesian (T.presentation.u i) x).flip inferInstance
    exact (RelativeBetti.BaseChange.Ultra.proper (T.presentation.f x i)).isClosedMap
  exact transfer T.presentation r (fun i=>DeligneIsotrivialPairs.unconditional (T.source i).p (T.source i).i (e i))

def Claims:=∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A:Family K} [Curves A] [IsSeparated A.p.left] {ι:Type} [Finite ι] {C:ι→Family K} (T:Cover A C)
    [∀i,IsProper (T.f i).left] [∀i,IsSeparated (C i).p.left],
    (∀i,Isotrivial (C i).p) → (∀i x,Nonempty (Point ((C i).top x))) → Concludes A
theorem verified:Claims:=by
  intro _ _ _ _ _ _ _ _ _ _ T _ _ e v
  exact covered T e v
end SharpPeriods.DeligneVaryingSingularities
