module

public import PeriodDiagramStack.Represent

@[expose] public section

/-!
# Recovering each fiber functional from ordinary cochain values
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramStack

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleBase
open Diagram.System Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (E : S.Presentation) (x : Pt K) (k : ℕ)
open AlgebraicBundlePeriod AlgebraicBundleLine AlgebraicBundleTransport AlgebraicBundleLimits

abbrev asSimplex {n i} (σ : Simp ((S.bundle.fiber x).X i) n) := ((Inside.fiber S x).map i).comp σ
abbrev regular {n i} (σ : Simp ((S.bundle.fiber x).X i) n) :=
  asSimplex S x σ ∈ ((Inside.tame S E {x}).sets i).pick n

variable [Algebra.FiniteType ℂ K] (v : S.rel.Z)

def Extracts (c : (S.bundle.fiber x).Cochain) : Prop :=
  (∀ z : (S.bundle.fiber x).cycles k, functional S E x k (S.rel.cls v)
    ((S.bundle.fiber x).classOf k z) = c.total k z.val) ∧
  ∀ n i (σ : Simp ((S.bundle.fiber x).X i) n) (h : regular S E x σ),
    c n i (atom σ) = integrate S E x v.val i n ⟨asSimplex S x σ,h⟩

theorem extract : ∃ c, Extracts S E x k v c := by
  obtain ⟨w,hw,h⟩ := represents S E x v
  let A := Inside.view (S := S) x (mem_singleton x)
  let u := A.z w
  refine ⟨Evaluation.cochain (S.fiber_cancel x) u.val,?_,?_⟩
  · intro z
    rw [AlgebraicBundlePeriod.functional, LinearMap.comp_apply,← hw]
    exact Evaluation.evaluate (S.fiber_cancel x) u.val k z.val
  intro n i σ hσ
  rw [Evaluation.simple]
  exact congrFun (congrFun (congrFun h i) n) ⟨asSimplex S x σ,hσ⟩

end SharpPeriods.DiagramStack
