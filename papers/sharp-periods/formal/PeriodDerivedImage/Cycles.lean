module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

@[expose] public section

/-!
# Short exact sequences of cycles
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace SharpPeriods.DerivedImage

open HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C]
variable (K : CochainComplex C ℤ)

theorem cycles_morphism (j : ℤ) :
    K.toCycles ((ComplexShape.up ℤ).prev j) j = (K.sc j).toCycles := by
  apply (cancel_mono (K.iCycles j)).mp
  rw [K.toCycles_i]
  exact (K.sc j).toCycles_i.symm

theorem exact_epi (i j : ℤ) (hj : i+1 = j) : K.ExactAt j ↔ Epi (K.toCycles i j) := by
  have hp : (ComplexShape.up ℤ).prev j = i := ComplexShape.prev_eq' _ hj
  rw [← hp, cycles_morphism]
  exact (K.sc j).exact_iff_epi_toCycles

theorem cycles_zero (i : ℤ) : K.iCycles i ≫ K.toCycles i (i+1) = 0 := by
  apply (cancel_mono (K.iCycles (i+1))).mp
  rw [Category.assoc, K.toCycles_i, K.iCycles_d, zero_comp]

def row (i : ℤ) := ShortComplex.mk (K.iCycles i) (K.toCycles i (i+1)) (cycles_zero K i)

def rowLimit (i : ℤ) : IsLimit (KernelFork.ofι (K.iCycles i) (cycles_zero K i)) := by
  refine KernelFork.IsLimit.ofι' _ _ fun f h => ?_
  have hf : f ≫ K.d i (i+1) = 0 := by
    rw [← K.toCycles_i, ← Category.assoc, h, zero_comp]
  exact ⟨K.liftCycles' f (i+1) rfl hf, K.liftCycles_i _ _ _ _⟩

theorem row_short (i : ℤ) (h : K.ExactAt (i+1)) : (row K i).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (rowLimit K i))
    (inferInstanceAs (Mono (K.iCycles i))) ((exact_epi K i (i+1) rfl).mp h)

end SharpPeriods.DerivedImage
