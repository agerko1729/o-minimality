module

public import PeriodDeligneReducedModification
public import PeriodIsotrivialCurves.Fiber

@[expose] public section

/-! # Both boundary conditions with unlabelled, possibly colliding markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedAdmissibility
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneMarkedReduction (Data)
open DeligneMarkedArrows (model new old fibers)
open DeligneProjectiveVariation (Systems)
open DeligneSubquotient (Has Both)
open DeligneSystems (Admissible)

open IsotrivialCurves (Local)
open IntrinsicFibers (start length)
open DeligneReducedSystems (OverSite)

variable (A:Family K) (M:∀k,A.MixedAt k) (k:ℕ)
def Piecewise (P:Piece (affine K)) :=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom) (u:A.supports V.support),
    @Site.piece _ V hs=P ∧ ∀n≤k,Both (A.mixed V.enter u n (M n)) (start n) (length n)
def Uniform := ∃D:Partition (affine K) univ,∀U∈D.pieces,Piecewise A M k U
variable [Eligible A] (e:Local A.p) (V:Site (affine K)) (D:Data V.enter A) (b:V.R) (d:b≠0)
  [Algebra.IsStandardSmooth ℂ (Away b)] [Smooth (affine (Away b)).hom]
  (u:A.supports (V.shrink b d).support) (v:(model D).supports (range (principal b).left))
include e in
theorem first (s:OverSite A k V D b d u v) (h:1≤k) : Both (structureOn A (principal b≫V.enter) u 1) 0 2 := by
  let B := model D
  have : IsFinite (B.i≫B.p).left := D.finite
  have : Etale (B.i≫B.p).left := D.etale
  exact s.2.2 h (IsotrivialCurves.firstLocal B.p B.i (principal b) v (e.pull V.enter) (s.1.first h))
include e in
theorem admissible (s:OverSite A k V D b d u v) :
    ∀n≤k,Both (structureOn A (principal b≫V.enter) u n) (start n) (length n) := by
  intro n hn
  by_cases r:n=1
  · subst n
    exact first A k e V D b d u v s hn
  simp only [start,length,ite_eq_right r]
  exact s.2.1.other n hn r

end SharpPeriods.DeligneMarkedAdmissibility


end

/-! ## Admissible mixed variations on singular projective curve families -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedAdmissibility
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneMarkedReduction (Data)
open DeligneMarkedArrows (model new old fibers)
open DeligneProjectiveVariation (Systems)
open DeligneSubquotient (Has Both)
open DeligneSystems (Admissible)

open IsotrivialCurves (Local)
open IntrinsicFibers (start length)
open DeligneReducedSystems (OverSite)

variable (A:Family K) (k:ℕ) [IsSeparated A.p.left]
def Solved := ∃ (_:Eligible A),Uniform A (mixed A) k

theorem curves [SmoothOfRelativeDimension 1 A.p.left] (e:Local A.p) (r:∀x,(A.mark x).Finite) : Solved A k := by
  obtain ⟨w,D,m⟩ := DeligneReducedSystems.curves A k e.curves r
  refine ⟨w,D,fun U hU => ?_⟩
  obtain ⟨V,Q,b,d,a,s,u,v,rfl,L⟩ := m U hU
  exact ⟨_,a,s,u,rfl,admissible A k e V Q b d u v L⟩

open DeligneFamilyModel (Presentation)
variable {A} {B:Family K} (T:Presentation A B)
def Resolved := ∃ (_:Eligible B),Uniform A (DeligneReducedModification.mixed T) k
theorem singular [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left] (e:Local B.p) : Resolved k T := by
  obtain ⟨w,D,m⟩ := DeligneReducedModification.curves T k e.curves
  refine ⟨w,D,fun U hU => ?_⟩
  obtain ⟨V,Q,b,d,a,s,u,v,h,rfl,_,L,R⟩ := m U hU
  refine ⟨V.shrink b d,a,s,h,rfl,fun n hn => ?_⟩
  by_cases r:n=1
  · subst n
    exact R.boundary (first B k e V Q b d u v L hn)
  simp only [start,length,ite_eq_right r]
  exact R.other n hn r

structure Claims : Prop where
  curves : ∀ {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    (A:Family K) (k:ℕ) [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left],
    Local A.p → (∀x,(A.mark x).Finite) → Solved A k
  singular : ∀ {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A:Family K} (k:ℕ) [IsSeparated A.p.left] {B:Family K} (T:Presentation A B)
    [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left],Local B.p → Resolved k T
theorem verified : Claims := ⟨@curves,@singular⟩

end SharpPeriods.DeligneMarkedAdmissibility
