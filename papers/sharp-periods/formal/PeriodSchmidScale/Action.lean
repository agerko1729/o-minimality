module

public import PeriodSchmidScale.Rank

@[expose] public section

/-!
# Horizontality descends to the graded flags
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


theorem moves (a : drops d N) {k : ℤ} {v : Vec r} (h : v∈weight d k) :
    N *ᵥ v∈weight d (k-2) := by
  intro i hi
  unfold mulVec dotProduct
  refine Finset.sum_eq_zero fun j _ => ?_
  change N i j*v j=0
  by_cases p : d j≤k
  · rw [a i j (by omega),zero_mul]
  rw [h j (by omega),mul_zero]

theorem action (a : drops d N) {k : ℤ} {v : Vec r} (h : v∈weight d k) :
    initial d N *ᵥ (head d k *ᵥ v)=head d (k-2) *ᵥ (N *ᵥ v) := by
  rw [mulVec_mulVec,mulVec_mulVec]
  ext i
  unfold mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  simp only [head,mul_diagonal,diagonal_mul,initial]
  by_cases t : k < d j
  · simp [h j t]
  by_cases u : d j<d i+2
  · simp [a i j u]
  by_cases w : d i=k-2
  · have p : d j=k := by omega
    simp [p,w]
  by_cases s : d j=k
  · simp [s,w,show d i+2≠k by omega]
  simp [s,w]

theorem stable (X : Submodule ℂ (Vec r)) : graded d X≤(graded d X).comap (degree d).mulVecLin := by
  refine iSup_le fun k v h => ?_
  change degree d *ᵥ v∈graded d X
  rw [(SchmidOrbit.mem_space k v).mp (part_space d X k h)]
  exact (graded d X).smul_mem _ (le_iSup (part d X) k h)

theorem transverse {X Y : Submodule ℂ (Vec r)} (a : drops d N) (b : X≤Y.comap N.mulVecLin) :
    graded d X≤(graded d Y).comap (initial d N).mulVecLin := by
  refine iSup_le fun k => ?_
  rintro _ ⟨v,⟨hx,hk⟩,rfl⟩
  change initial d N *ᵥ (head d k *ᵥ v)∈graded d Y
  rw [action d N a hk]
  exact le_iSup (part d Y) (k-2) ⟨N *ᵥ v,⟨b hx,moves d N a hk⟩,rfl⟩

theorem drops_of (h : ∀ k,weight d k≤(weight d (k-2)).comap N.mulVecLin) : drops d N := by
  intro i j e
  have v : Pi.single j 1∈weight d (d j) := by
    intro k m
    simp [show k≠j by rintro rfl;omega]
  have k := h (d j) v i (by omega)
  simpa using k

theorem initial_neg : initial d (-N)= -initial d N := by
  ext i j
  simp only [initial,Matrix.neg_apply]
  split_ifs <;> simp

theorem drops_neg (h : drops d N) : drops d (-N) := by
  intro i j a
  simp [h i j a]


end SharpPeriods.SchmidScale
