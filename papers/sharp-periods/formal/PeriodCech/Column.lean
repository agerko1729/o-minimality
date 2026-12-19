module

public import PeriodCech.Cancel

@[expose] public section

/-!
# Embedding the horizontal rows in chains of the common space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m n : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D)

def column (i : Index m) (n : ℕ) := mapping (T.map i) n

theorem column_range (i : Index m) (n : ℕ) :
    (T.column i n).range = supports (within (U.intersection A i) n) := by
  rw [column,Diagram.embedded_range _ (T.embedding i),T.image]

theorem column_within (i : Index m) (x : Chain (D.X i) n) :
    T.column i n x ∈ supports (within (U.intersection A i) n) := by
  rw [← T.column_range]
  exact ⟨x,rfl⟩

theorem column_injective (i : Index m) (n : ℕ) : Function.Injective (T.column i n) :=
  map_injective _ (T.embedding i).injective n

theorem column_edge (i j : Index m) (z : Chain (D.X j) n) :
    T.column i n (D.edge i j n z) = coefficient i j • T.column j n z := by
  rw [D.edge_apply,map_sum]
  simp only [map_smul,column,← mapping_comp,T.comm,← Finset.sum_smul]
  exact congrArg (fun v : ℂ => v • T.column j n z) (weight_sum i j)

theorem horizontal (i : Index m) (z : D.Layer n) :
    T.column i n (D.horiz n z i) = ∑ j : Index m, coefficient i j • T.column j n (z j) := by
  rw [D.horiz_apply,map_sum]
  exact Finset.sum_congr rfl (fun j _ => T.column_edge i j _)

/-- The coefficient of one fixed simplex in every column. -/
def read (z : D.Layer n) (σ : Simp X n) (i : Index m) := T.column i n (z i) σ

theorem read_injective {z w : D.Layer n} (h : T.read z = T.read w) : z = w := by
  funext i
  apply T.column_injective i n
  exact Finsupp.ext (fun σ => congrFun (congrFun h σ) i)

@[simp] theorem read_zero (σ : Simp X n) (i : Index m) : T.read 0 σ i = 0 := by simp [read]

theorem read_horiz (z : D.Layer n) (σ : Simp X n) : T.read (D.horiz n z) σ = matrix (T.read z σ) := by
  funext i
  rw [read,T.horizontal,Finsupp.finsetSum_apply]
  rfl

theorem kept {z : D.Layer n} {σ : Simp X n} {i : Index m} (h : T.read z σ i ≠ 0) :
    σ ∈ within (U.intersection A i) n := T.column_within i (z i) (Finsupp.mem_support_iff.mpr h)

theorem outside (z : D.Layer n) {σ : Simp X n} (hσ : σ ∉ within A n) : Outside (T.read z σ) := by
  intro i hi
  by_contra h
  have he := T.kept h
  exact hσ (fun x => by simpa [Cover.part] using he x 0 hi)

end Cover.Atlas
end SharpPeriods.Cech
