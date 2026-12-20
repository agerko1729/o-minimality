module

public import PeriodSchmidSplit.Relations

@[expose] public section

/-!
# Complementary ranges of the Hodge grading
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}


variable {n : ℕ}
namespace Pieces
variable (P : Pieces r n)

def supported (a : Fin n → Prop) : Submodule ℂ (Vec r) where
  carrier := {v|∀ i,¬a i → P.E i *ᵥ v=0}
  zero_mem' _ _ := mulVec_zero _
  add_mem' h g i k := by rw [mulVec_add,h i k,g i k,add_zero]
  smul_mem' a _ h i k := by rw [mulVec_smul,h i k,smul_zero]

abbrev top (p : ℤ) := P.supported (fun i => p ≤ i.val)
abbrev bottom (p : ℤ) := P.supported (fun i => (i.val:ℤ)<p)

theorem supported_mono {a b : Fin n → Prop} (t : ∀ i,a i → b i) : P.supported a≤P.supported b :=
  fun _ h i hi => h i (mt (t i) hi)

theorem down : Antitone P.top := fun _ _ h => P.supported_mono (fun _ t => h.trans t)
theorem up : Monotone P.bottom := fun _ _ h => P.supported_mono (fun _ t => t.trans_le h)

theorem first {x : Vec r} (t : x∈P.bottom 0) : x=0 := by
  rw [← P.sum x]
  exact Finset.sum_eq_zero fun i _ => t i (by omega)

theorem last {x : Vec r} (t : x∈P.top n) : x=0 := by
  rw [← P.sum x]
  exact Finset.sum_eq_zero fun i _ => t i (by have := i.isLt;omega)

theorem preserves (a : Fin n → Prop) {T : Mat r} (h : ∀ i,P.E i*T=T*P.E i) {x : Vec r}
    (e : x∈P.supported a) : T *ᵥ x∈P.supported a := by
  intro i k
  rw [mulVec_mulVec,h,← mulVec_mulVec,e i k,mulVec_zero]

theorem at_edge {T : Mat r} {d : ℤ} (h : P.shift T d) {x : Vec r} (i : Fin n)
    (e : ∀ j : Fin n,(i.val:ℤ)-j.val=d → P.E j *ᵥ x=0) : P.E i *ᵥ (T *ᵥ x)=0 := by
  rw [mulVec_mulVec,← P.row,sum_mulVec]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases k : (i.val:ℤ)-j.val=d
  · rw [block,← mulVec_mulVec,e j k,mulVec_zero]
  rw [h i j k,zero_mulVec]
end Pieces


end SharpPeriods.SchmidSplit
