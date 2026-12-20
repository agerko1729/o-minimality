module

public import PeriodSchmidScale.Adjoint

@[expose] public section

/-!
# Leading terms of vectors in a filtered space with a chosen grading
-/

noncomputable section

namespace SharpPeriods.SchmidScale

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


def weight (k : ℤ) : Submodule ℂ (Vec r) where
  carrier := {v|∀ i,k<d i → v i=0}
  zero_mem' _ _ := rfl
  add_mem' h g i p := by rw [Pi.add_apply,h i p,g i p,zero_add]
  smul_mem' _ _ h i p := by rw [Pi.smul_apply,h i p,smul_zero]

abbrev space := SchmidOrbit.space (degree d)
def head (k : ℤ) := diagonal (fun i => if d i=k then (1:ℂ) else 0)

theorem head_apply (k : ℤ) (x : Vec r) (i : Fin r) :
    (head d k *ᵥ x) i=if d i=k then x i else 0 := by simp [head,mulVec_diagonal]

theorem mem_space (k : ℤ) (x : Vec r) : x ∈ space d k ↔ ∀ i,d i≠k → x i=0 := by
  rw [space,SchmidOrbit.mem_space,funext_iff]
  simp only [degree,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro e i n
    by_contra n'
    exact n (Int.cast_injective (mul_right_cancel₀ n' (e i)))
  intro e i
  by_cases w : d i=k
  · rw [w]
  simp [e i w]

theorem homogeneous (k : ℤ) (x : Vec r) : head d k *ᵥ x∈space d k :=
  (mem_space d k _).mpr (fun i h => by simp [head_apply,h])

theorem retraction (k : ℤ) (x : Vec r) (h : x∈space d k) : head d k *ᵥ x=x := by
  ext i
  rw [head_apply]
  split_ifs with t
  · rfl
  exact ((mem_space d k x).mp h i t).symm

theorem nested (k : ℤ) : space d k ≤ weight d k :=
  fun x h i p => (mem_space d k x).mp h i p.ne'

theorem increasing : Monotone (weight d) := fun _ _ h _ v i p => v i (h.trans_lt p)

theorem lower (k : ℤ) (x : Vec r) (v : x∈weight d k) :
    head d k *ᵥ x=0 ↔ x∈weight d (k-1) := by
  constructor
  · intro h i t
    by_cases w : d i=k
    · simpa [head_apply,w] using congrFun h i
    exact v i (by omega)
  intro h
  funext i
  rw [head_apply]
  split_ifs with w
  · exact h i (by omega)
  rfl

def part (X : Submodule ℂ (Vec r)) (k : ℤ) := (X⊓weight d k).map (head d k).mulVecLin
def graded (X : Submodule ℂ (Vec r)) := ⨆ k,part d X k

theorem part_space (X : Submodule ℂ (Vec r)) (k : ℤ) : part d X k≤space d k := by
  rintro _ ⟨x,_,rfl⟩
  exact homogeneous d k x

theorem project (X : Submodule ℂ (Vec r)) (k : ℤ) :
    graded d X ≤ (part d X k).comap (head d k).mulVecLin := by
  refine iSup_le fun j x hx => ?_
  change head d k *ᵥ x ∈ part d X k
  have m := part_space d X j hx
  by_cases h : j=k
  · subst j
    rwa [retraction d k x m]
  have p : head d k *ᵥ x=0 := by
    ext i
    simp only [head_apply,Pi.zero_apply]
    split_ifs with e
    · exact (mem_space d j x).mp m i (by omega)
    rfl
  rw [p]
  exact Submodule.zero_mem _

theorem intersection (X : Submodule ℂ (Vec r)) (k : ℤ) :
    graded d X ⊓ space d k=part d X k := by
  apply le_antisymm _ (le_inf (le_iSup _ k) (part_space d X k))
  rintro x ⟨hx,hk⟩
  rw [← retraction d k x hk]
  exact project d X k hx


end SharpPeriods.SchmidScale
