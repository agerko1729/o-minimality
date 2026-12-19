module

public import PeriodCech.Exact

@[expose] public section

/-!
# Single-layer lifts of cover-subordinate chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m n k : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D)

def place (n : ℕ) (x : D.Layer n) : D.Total := Pi.single n x

@[simp] theorem place_eq (z : D.Layer n) : place n z n = z := Pi.single_eq_same _ _
theorem place_ne (z : D.Layer n) {j : ℕ} (h : j ≠ n) : place n z j = 0 := Pi.single_eq_of_ne h _

theorem place_grade {z : D.Layer n} (h : ∀ i : Index m, n + level i ≠ k → z i = 0) : place n z ∈ D.grade k := by
  intro j i hi
  by_cases he : j = n
  · subst j; rw [place_eq]; exact h i hi
  rw [place_ne z he]; rfl

theorem above_grade {z : D.Total} (hz : z ∈ D.grade k) {j : ℕ} (h : k < j) : z j = 0 :=
  funext (fun i => hz _ _ (by omega))

def project (n : ℕ) := (T.augment n).comp (LinearMap.proj (R := ℂ) (φ := D.Layer) n)

theorem project_single (a : Fin m) (v : Chain (D.X (single a)) n) :
    ∃ z ∈ D.grade n, T.project n z = T.column (single a) n v := by
  let u : D.Layer n := Pi.single (single a) v
  refine ⟨place n u,place_grade (fun i hi => ?_),?_⟩
  · have he : i ≠ single a := fun h => hi (by rw [h,level_single,add_zero])
    exact Pi.single_eq_of_ne he _
  change T.augment n (place n u n) = _
  rw [place_eq]
  change ∑ i, T.column (single i) n (u (single i)) = _
  rw [Finset.sum_eq_single a]
  · simp [u]
  · intro i _ hi
    rw [show u (single i) = 0 from Pi.single_eq_of_ne (single_injective.ne hi) _,map_zero]
  simp

theorem project_lift {c : Chain X n} (h : c ∈ supports (U.small n)) :
    ∃ z ∈ D.grade n, T.project n z = c := by
  change c ∈ (D.grade n).map (T.project n)
  refine apply_supported (LinearMap.id : Chain X n →ₗ[ℂ] Chain X n) ?_ h
  rintro σ ⟨a,ha⟩
  have he : atom σ ∈ (T.column (single a) n).range := by
    rw [T.column_range,U.intersection_single]
    exact supported_atom ha
  obtain ⟨v,hv⟩ := he
  obtain ⟨z,hz,he⟩ := T.project_single a v
  exact ⟨z,hz,he.trans hv⟩

end Cover.Atlas
end SharpPeriods.Cech
