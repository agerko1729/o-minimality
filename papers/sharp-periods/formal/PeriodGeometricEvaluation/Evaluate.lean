module

public import PeriodGeometricEvaluation.Extend

@[expose] public section

/-!
# Diagram de Rham comparison agrees with ordinary integration on tame cycles
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricEvaluation

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open Diagram.System Cycles.Chains
open scoped AffineRings

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (E : S.Presentation) (k : ℕ)

abbrev integrals (v : S.absolute.E) : S.space.Cochain :=
  fun n i => ((S.tame E).sets i).eval ((S.integrate E).total.f v i) n

theorem integrals_atom (v : S.absolute.E) (n : ℕ) (i : G.Node)
    (σ : AlgebraicBundleCompare.simplex (E i) univ n) :
    integrals S E v n i (atom σ.val) = AlgebraicBundleCompare.read (E i) univ n (v i n) σ :=
  ((S.tame E).sets i).at_atom _ σ.prop

def Tame (x : S.space.Total) : Prop :=
  ∀ n i, x n i ∈ supports (((S.tame E).sets i).pick n)

theorem integrates (v : S.absolute.Z) (x : S.space.cycles k) (hx : Tame S E x.val) :
    S.read E k (S.absolute.cls v) (S.space.classOf k x) = (integrals S E v.val).total k x.val := by
  obtain ⟨w,hw,h⟩ := represents S E v
  rw [Rings.read,LinearMap.comp_apply,← hw]
  change Evaluation.value S.square k w.val x.val = _
  rw [Evaluation.evaluate]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_atoms (x.val n i),map_sum,map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have he := hx n i hσ
  rw [map_smul,map_smul,Evaluation.simple,integrals,((S.tame E).sets i).at_atom _ he]
  exact congrArg (_ • ·) (congrFun (congrFun (congrFun h i) n) ⟨σ,he⟩)

end SharpPeriods.GeometricEvaluation
