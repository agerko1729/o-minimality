module

public import PeriodSplitSymmetry.Cycle

@[expose] public section

/-!
# An absolute symmetry without fixed cohomology splits the relative weights
-/

noncomputable section

namespace SharpPeriods.SplitSymmetry

open Function Set CategoryTheory AlgebraicGeometry
open WeightRetractions (Retracts Good Keeps Split)
open DeligneGeometry (Mixed)
open RationalHodge (Agrees fractions)
open SaitoExact (RationalMap)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} {M : Mixed L} {R : Mixed K}

open Cycles.Transport (pair pair_ext singular)
open Cycles.Chains (IsCycle Chain mapping underlying boundary within supports Represents)
open DelignePairWeights (forget)
open RelativeBetti (pull Cohomology)
variable {X : TopCat.{0}} {A : Set X} (f : pair A ⟶ pair A) (n : ℕ)
def absolute : pair (∅:Set X) ⟶ pair (∅:Set X) := DeligneExcision.move (underlying f) (by simp)
def NoFixed := ∀x∈(DelignePairWeights.pull A n).range,pull n (absolute f) x=x → x=0

theorem restrict : (DelignePairWeights.pull A n).comp (pull n f)=
    (pull n (absolute f)).comp (DelignePairWeights.pull A n) := by
  have t : forget A ≫ f=absolute f ≫ forget A := pair_ext rfl
  unfold DelignePairWeights.pull
  rw [←DeligneExceptional.pull_comp,←DeligneExceptional.pull_comp,t]

theorem iff_kernel (s : Marks f) (t : NoFixed f n) (x : Cohomology (pair A) n) :
    pull n f x=x ↔ x∈(DelignePairWeights.pull A n).ker := by
  refine ⟨fun w => t _ ⟨x,rfl⟩ ?_,on_boundary f n s x⟩
  have e := LinearMap.congr_fun (restrict f n) x
  simp only [LinearMap.comp_apply,w] at e
  exact e.symm

theorem two {N : Mixed (RelativeBetti.lattice (pair A) n)} (v : N.W=DelignePairWeights.W A n)
    (p : N.Maps N (pull n f)) (s : Marks f) (t : NoFixed f n) (k : ℤ) : Split N (N.W k) := by
  have j := congrFun v k
  unfold DelignePairWeights.W at j
  split_ifs at j with a b
  · rw [j];exact WeightRetractions.split_top N
  · apply fixed p;intro x
    rw [j];exact iff_kernel f n s t x
  rw [j];exact WeightRetractions.split_bot N


end SharpPeriods.SplitSymmetry
