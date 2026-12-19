module

public import PeriodCech.Fill

@[expose] public section

/-!
# Exactness of the augmented Čech rows for relative singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m n k : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D) {z : D.Layer n}

theorem horizontal_fill (hz : D.horiz n z = 0) (ha : T.augment n z ∈ supports (within A n)) :
    D.horiz n (T.fillRow z) = z := by
  apply T.read_injective
  funext σ
  rw [T.read_horiz,T.read_fill]
  have he (i) : matrix (T.read z σ) i = 0 := by rw [← T.read_horiz,hz,T.read_zero]
  have hp : T.pivot z σ = 0 ∨ Outside (T.read z σ) ∧ total (T.read z σ) = 0 := by
    by_cases h : σ ∈ within A n
    · exact Or.inl (by simp [pivot,h])
    right
    refine ⟨T.outside z h,?_⟩
    rw [← T.augment_eq]
    exact by_contra (fun hn => h (ha (Finsupp.mem_support_iff.mpr hn)))
  exact funext (liftRow_eq he hp)

theorem fill_homogeneous (h : ∀ i : Index m, n + level i ≠ k → z i = 0)
    (i : Index m) (hi : n + level i ≠ k+1) : T.fillRow z i = 0 := by
  apply T.column_injective i n
  rw [map_zero]
  ext σ
  change T.read (T.fillRow z) σ i = 0
  rw [T.read_fill]
  by_contra he
  obtain ⟨j,hj,hp,hs⟩ := liftRow_support he
  have ht := (show Adj j i from ⟨_,hp,hs⟩).order
  have hz := h j (by omega)
  simp [read,hz] at hj

theorem augment_homogeneous {z : D.Total} (hz : z ∈ D.grade k) (h : n ≠ k) :
    T.augment n (z n) = 0 := by
  change ∑ i, T.column (single i) n (z n (single i)) = 0
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have he : z n (single i) = 0 := hz _ _ (by simpa only [shape,level_single,add_zero] using h)
  rw [he,map_zero]

end Cover.Atlas
end SharpPeriods.Cech
