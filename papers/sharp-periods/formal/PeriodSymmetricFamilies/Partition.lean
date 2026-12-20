module

public import PeriodSymmetricFamilies.Point

@[expose] public section

/-!
# Simultaneous admissibility for varying curves with fiberwise rational splitting
-/

noncomputable section

namespace SharpPeriods.SymmetricFamilies

open Set Function AlgebraicGeometry CategoryTheory
open Schemes (Space affine principal Away)
open GeometricStrata RelativeBetti.Geometric
open DeligneFamilyMap (Family)
open DeligneMarkedModel (Eligible mixed structureOn)
open WeightRetractions (Split)
open DeligneSubquotient (Has Both)
open IntrinsicFibers (start length)
open scoped Classical AlgebraicGeometry Schemes Topology
set_option autoImplicit false
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  (A : Family K)


open DeligneMarkedAdmissibility (Uniform Solved Resolved)
open DeligneFamilyModel (Presentation)
open DeligneProjectiveCurves (Curves)
variable (k : ℕ) [IsSeparated A.p.left]
omit [IsSeparated A.p.left] in
theorem uniform [Eligible A] (r : DeligneReducedSystems.Stratified A k)
    (t : SplitAt A 1 (mixed A 1)) : Uniform A (mixed A) k := by
  obtain ⟨D,u⟩ := r
  refine ⟨D,fun P v => ?_⟩
  obtain ⟨V,B,b,d,a,s,w,v',rfl,R⟩ := u P v
  refine ⟨V.shrink b d,a,s,w,rfl,fun n hn => ?_⟩
  by_cases l : n=1
  · subst n;exact realized A 1 _ _ _ t (R.2.1.first hn)
  simp only [start,length,ite_eq_right l]
  exact R.2.1.other n hn l

theorem curves [SmoothOfRelativeDimension 1 A.p.left] (s : Curves A.p) (r : ∀x,(A.mark x).Finite)
    (t : Covers A) : Solved A k := by
  obtain ⟨a,d⟩ := DeligneReducedSystems.curves A k s r
  exact ⟨a,uniform A k d (geometric A t)⟩

variable {A} {B : Family K} (T : Presentation A B)
theorem singular [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left] (s : Curves B.p)
    (t : Covers B) : Resolved k T := by
  obtain ⟨w,D,u⟩ := DeligneReducedModification.curves T k s
  refine ⟨w,D,fun U v => ?_⟩
  obtain ⟨V,Q,b,d,a,c,y,z,h,rfl,_,L,R⟩ := u U v
  refine ⟨V.shrink b d,a,c,h,rfl,fun n hn => ?_⟩
  by_cases l : n=1
  · subst n;exact R.boundary (realized B 1 _ _ _ (geometric B t) (L.2.1.first hn))
  simp only [start,length,ite_eq_right l]
  exact R.other n hn l


end SharpPeriods.SymmetricFamilies
