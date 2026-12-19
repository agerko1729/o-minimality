module

public import PeriodCech.Refinement

@[expose] public section

/-!
# Pushing total chains from a finer cover to a coarser one
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {m l k n : ℕ}
  {U : Cover X m} {V : Cover X l} {A : Set X}
  {D : Diagram.System (shape m)} {E : Diagram.System (shape l)}
namespace Refinement

variable (F : Refinement U V) (P : U.Atlas A D) (Q : V.Atlas A E)

def term (n : ℕ) (i : Index l) (j : Index m) : Chain (D.X j) n →ₗ[ℂ] Chain (E.X i) n :=
  if h : F.target j = i then h ▸ (F.weight j • mapping (F.link P Q j) n) else 0

@[simp] theorem term_same (n : ℕ) (j : Index m) :
    F.term P Q n (F.target j) j = F.weight j • mapping (F.link P Q j) n := by
  simp [term]

theorem term_ne (n : ℕ) {i : Index l} {j : Index m} (h : F.target j ≠ i) : F.term P Q n i j = 0 := by
  simp [term,h]

theorem column_term (i : Index l) (j : Index m) (x : Chain (D.X j) n) :
    Q.column i n (F.term P Q n i j x) = Change.entry F.chart i j • P.column j n x := by
  by_cases h : F.target j = i
  · subst i
    rw [term_same,LinearMap.smul_apply,map_smul,mapping_link]
    rfl
  rw [term_ne _ _ _ _ h,LinearMap.zero_apply,map_zero,Change.entry_eq,ite_eq_right (Ne.symm h),zero_smul]

def forward : D.Total →ₗ[ℂ] E.Total where
  toFun x n i := ∑ j, F.term P Q n i j (x n j)
  map_add' _ _ := by funext n i; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by funext n i; simp [Finset.smul_sum]

theorem column_forward (x : D.Total) (n : ℕ) (i : Index l) :
    Q.column i n (F.forward P Q x n i) = ∑ j, Change.entry F.chart i j • P.column j n (x n j) := by
  change Q.column i n (∑ j, F.term P Q n i j (x n j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => F.column_term P Q i j _)

theorem grade {x : D.Total} (hx : x ∈ D.grade k) : F.forward P Q x ∈ E.grade k := by
  intro n i hi
  apply Q.column_injective i n
  rw [column_forward,map_zero]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases h : Change.entry F.chart i j = 0
  · rw [h,zero_smul]
  have he : (shape l).level i = (shape m).level j := (Change.entry_support F.chart h).2
  rw [hx _ _ (he ▸ hi),map_zero,smul_zero]

end Refinement
end SharpPeriods.Cech
