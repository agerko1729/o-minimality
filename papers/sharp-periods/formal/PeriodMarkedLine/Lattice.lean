module

public import PeriodMarkedLine.Coordinates

@[expose] public section

/-!
# An exact integral lattice test in Betti coordinates
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)

open PathCocycles (Arc)
open PuncturePeriods (Radius turn pole)
variable {a b} (h : Distinct a b)
namespace Cuts
variable {h} (s : Cuts h)
open RelativeBetti (lattice)

theorem lattice_iff (x : V a b) :
    x∈lattice (pair a b) 1 ↔ ∀ i,∃ c : ℤ,(c:ℂ)=x (s.betti i) := by
  constructor
  · intro e i
    rw [← s.inc i]
    exact e (s.integers i)
  intro e z
  choose p hp using e
  refine ⟨∑ i, s.integers.repr z i*p i,?_⟩
  have q (i : Index n m) (d : ℤ) :
      (d:ℂ)*(p i:ℂ) = x (RelativeBetti.inc (pair a b) 1 (d • s.integers i)) := by
    rw [map_zsmul,inc,hp,← Int.cast_smul_eq_zsmul ℂ,map_smul,smul_eq_mul]
  conv_rhs => rw [← s.integers.sum_repr z,map_sum,map_sum]
  simp only [Int.cast_sum,Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => (q i _).trans (congrArg (fun v => x (RelativeBetti.inc _ _ v)) ?_)
  simpa only [Int.cast_id] using (Int.cast_smul_eq_zsmul ℤ (s.integers.repr z i) (s.integers i)).symm

theorem dual_integral (i : Index n m) : s.dual i ∈ lattice (pair a b) 1 := by
  apply (s.lattice_iff _).mpr
  intro j
  rw [s.betti_apply,s.kronecker]
  exact ⟨if i=j then 1 else 0,by simp⟩

end Cuts


end SharpPeriods.MarkedLine
