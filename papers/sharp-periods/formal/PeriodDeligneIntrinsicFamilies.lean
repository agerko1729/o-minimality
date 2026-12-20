module

public import PeriodDeligneProperCurves
public import PeriodDeligneMarkedAdmissibility

@[expose] public section

/-! # A variation of the intrinsic filtrations on the original complex fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntrinsicFamilies
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)

open DeligneSubquotient (Has Both)
open DeligneMarkedAdmissibility (Uniform)
variable (A) [IsSeparated A.p.left]
def Computes (w:∀k,A.MixedAt k) := ∀(x:Character K),
  Nonempty (DeligneCurveModels.Model (A.top x)) ∧
  ∃e:(A.mark x).Finite,∀(R:DeligneCurveModels.Model (A.top x)) k,
    w k x=DeligneIntegralCurves.value R (.inl e) k
omit [Algebra.FiniteType ℂ K] in
theorem unique {w y:∀k,A.MixedAt k} (h:Computes A w) (g:Computes A y) : w=y := by
  funext k x
  obtain ⟨⟨D⟩,_,s⟩ := h x
  exact (s D k).trans ((g x).2.choose_spec D k).symm

def On (w:∀k,A.MixedAt k) (k:ℕ) (P:Piece (affine K)) :=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom) (u:A.supports V.support),
    @Site.piece _ V hs=P ∧ (1≤k → Has (A.mixed V.enter u 1 (w 1)) 0 2) ∧
      ∀n≤k,n≠1 → Both (A.mixed V.enter u n (w n)) n 1
def Varies (w:∀k,A.MixedAt k) (k:ℕ) :=
  ∃D:Partition (affine K) univ,∀U∈D.pieces,On A w k U
def Conclusion (p:Prop) := ∃! w:∀k,A.MixedAt k,Computes A w ∧
  ∀k,Varies A w k ∧ (p → Uniform A w k)

def Proper := ∀x:Character K, IsProper (A.top x).hom ∧ AlgebraicGeometry.IsIntegral (A.top x).left
omit [IsSeparated A.p.left] [Algebra.FiniteType ℂ K] in
theorem projective [SmoothOfRelativeDimension 1 A.p.left] (b:Proper A) : DeligneProjectiveCurves.Curves A.p := by
  intro x
  obtain ⟨p,i⟩ := b x
  have : SmoothOfRelativeDimension 1 (A.top x).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left (specMap x).left))
  exact ⟨DeligneSmoothCompletion.projective (X:=A.top x),i⟩

end SharpPeriods.DeligneIntrinsicFamilies


end

/-! ## Smooth proper families with arbitrary unlabelled finite markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntrinsicFamilies
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)

open DeligneSubquotient (Has Both)
open DeligneMarkedAdmissibility (Uniform)
variable (A) [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left]
    (b:Proper A) (f:∀x,(A.mark x).Finite)
include b f in
theorem smooth : Conclusion A (IsotrivialCurves.Local A.p) := by
  have : Eligible A := ⟨DeligneProjectiveCurves.family A.p (projective A b),f⟩
  let w := DeligneMarkedModel.mixed A
  have h : Computes A w := by
    intro x
    obtain ⟨p,i⟩ := b x
    have : SmoothOfRelativeDimension 1 (A.top x).hom :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left (specMap x).left))
    have t := DeligneDimensionOne.smooth (A.top x)
    refine ⟨⟨DeligneIntegralCurves.model t⟩,f x,fun R k => ?_⟩
    exact (DeligneProperCurves.smooth t (f x) k).symm.trans ((DeligneIntegralCurves.intrinsic t (.inl (f x)) k).modified R)
  refine ⟨w,⟨h,fun k => ⟨?_,fun s => ?_⟩⟩,fun y v => unique A v.1 h⟩
  · have := SmoothOfRelativeDimension.smooth 1 A.p.left
    obtain ⟨D,r⟩ := DeligneReducedSystems.stratify A k
    refine ⟨D,fun U v => ?_⟩
    obtain ⟨V,L,a,d,s,t,u,z,rfl,q⟩ := r U v
    exact ⟨V.shrink a d,s,t,u,rfl,q.2.1.first,q.2.1.other⟩
  exact (DeligneMarkedAdmissibility.curves A k s f).choose_spec

end SharpPeriods.DeligneIntrinsicFamilies


end

/-! ## Singular modifications with no regularity assumption on the target -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntrinsicFamilies
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)

open DeligneSubquotient (Has Both)
open DeligneMarkedAdmissibility (Uniform)
variable [IsSeparated A.p.left] [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left]
    (b:Proper B)
include T b in
theorem singular : Conclusion A (IsotrivialCurves.Local B.p) := by
  have : Eligible B := DeligneReducedModification.eligible T (DeligneProjectiveCurves.family B.p (projective B b))
  let w := DeligneReducedModification.mixed T
  have h : Computes A w := by
    intro x
    let D := DeligneReducedModification.model T x
    let L := DeligneReducedModification.large T x
    have : IsProper D.Y.hom := (b x).1
    have : AlgebraicGeometry.IsIntegral D.Y.left := (b x).2
    have : SmoothOfRelativeDimension 1 D.Y.hom :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd B.p.left (specMap x).left))
    exact ⟨⟨DeligneProperCurves.model D⟩,L.fin,DeligneProperCurves.agrees D L⟩
  refine ⟨w,⟨h,fun k => ⟨?_,fun s => ?_⟩⟩,fun y v => unique A v.1 h⟩
  · have := SmoothOfRelativeDimension.smooth 1 B.p.left
    obtain ⟨D,r⟩ := DeligneReducedModification.partition T k
    refine ⟨D,fun U v => ?_⟩
    obtain ⟨V,L,a,d,s,t,u,z,y,rfl,_,_,q⟩ := r U v
    exact ⟨V.shrink a d,s,t,y,rfl,q.first,q.other⟩
  exact (DeligneMarkedAdmissibility.singular k T s).choose_spec

structure Claims : Prop where
  smooth : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (A:Family K)
    [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left],Proper A → (∀x,(A.mark x).Finite) →
      Conclusion A (IsotrivialCurves.Local A.p)
  singular : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {A B:Family K}
    (_:Presentation A B) [IsSeparated A.p.left] [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left],
      Proper B → Conclusion A (IsotrivialCurves.Local B.p)

theorem verified : Claims := ⟨@smooth,@singular⟩

end SharpPeriods.DeligneIntrinsicFamilies
