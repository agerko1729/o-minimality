module

public import PeriodSpecialization.Jets

@[expose] public section

/-!
# Strict descent through the order filtration of the graph direct image
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function


set_option autoImplicit false

noncomputable section

/-!
## Eliminating the top normal coefficient without changing the target image
-/

section Trim

namespace Jets
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  {E : EulerOp R N} (D : Normal E)

def trim (k : ℕ) (x : Jets N) : Jets N :=
  x + E.constants ((k+1:ℕ) : ℚ)⁻¹ • along D (down R N x)

theorem trim_base (k : ℕ) (x : N) : trim D k (base R N x) = base R N x := by
  simp [trim]

theorem trim_target (k : ℕ) (x : Jets N) :
    trim D k (target E.t x) = target E.t (trim D k x) := by
  rw [trim,trim,map_add,map_smul,down_target,along_target]

theorem inv_nat (k : ℕ) (x : N) : E.constants ((k+1:ℕ) : ℚ)⁻¹ • (k+1) • x = x := by
  have hn : ((k+1:ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [← Nat.cast_smul_eq_nsmul R,smul_smul,← map_natCast E.constants,← map_mul,
    inv_mul_cancel₀ hn,map_one,one_smul]

theorem trim_degree {x : Jets N} {k : ℕ} (hx : degree x (k+1)) :
    degree (trim D k x) k := by
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hz : x (j+1+1) = 0 := hx _ (by omega)
  change x (j+1) + E.constants ((k+1:ℕ) : ℚ)⁻¹ •
    (D.deriv ((j+1+1) • x (j+1+1)) - (j+1) • x (j+1)) = 0
  rw [hz,smul_zero,map_zero,zero_sub,smul_neg]
  by_cases he : j = k
  · rw [he,inv_nat,add_neg_cancel]
  · rw [hx (j+1) (by omega),smul_zero,smul_zero,neg_zero,add_zero]

/-- A preimage of a constant jet in a subspace stable under trimming
can be chosen constant. This avoids any torsion freeness assumption. -/
theorem lift_base (P : Submodule R (Jets N)) (hp : ∀ k, Set.MapsTo (trim D k) P P)
    {y : N} {x : Jets N} (hx : x ∈ P) (hy : target E.t x = base R N y)
    {k : ℕ} (hk : degree x k) : ∃ z, base R N z ∈ P ∧ E.t • z = y := by
  induction k generalizing x with
  | zero =>
    rw [degree_zero (R := R) hk] at hx hy
    rw [target_base] at hy
    exact ⟨_,hx,congrFun hy 0⟩
  | succ k ih =>
    exact ih (hp k hx) (by rw [← trim_target,hy,trim_base]) (trim_degree D hk)

end Jets

end Trim

/-!
## Strict descent through the order filtration of the graph direct image
-/

section Order

namespace Jets
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  (H : Coherent R N)

/-- The graph embedding shifts the left Hodge filtration by one. -/
def order (p : ℤ) : Submodule R (Jets N) where
  carrier := {x | (∃ k, degree x k) ∧ ∀ i : ℕ, x i ∈ H.F (p-i-1)}
  zero_mem' := ⟨⟨0,fun _ _ => rfl⟩,fun _ => Submodule.zero_mem _⟩
  add_mem' {x y} hx hy := by
    obtain ⟨k,hk⟩ := hx.1
    obtain ⟨l,hl⟩ := hy.1
    refine ⟨⟨max k l,fun i hi => ?_⟩,fun i => Submodule.add_mem _ (hx.2 i) (hy.2 i)⟩
    rw [Pi.add_apply,hk i (lt_of_le_of_lt (le_max_left _ _) hi),
      hl i (lt_of_le_of_lt (le_max_right _ _) hi),add_zero]
  smul_mem' c x hx := by
    obtain ⟨k,hk⟩ := hx.1
    exact ⟨⟨k,fun i hi => by rw [Pi.smul_apply,hk i hi,smul_zero]⟩,
      fun i => Submodule.smul_mem _ c (hx.2 i)⟩

theorem order_base (p : ℤ) (x : N) : base R N x ∈ order H (p+1) ↔ x ∈ H.F p := by
  constructor
  · intro h
    simpa using h.2 0
  · intro h
    refine ⟨⟨0,fun i hi => ite_eq_right (Nat.ne_of_gt hi)⟩,fun i => ?_⟩
    cases i with
    | zero => simpa using h
    | succ i => simp

theorem order_mono : Monotone (order H) := by
  intro p q hp x hx
  exact ⟨hx.1,fun i => H.increasing (by omega) (hx.2 i)⟩

theorem down_order (p : ℤ) : Set.MapsTo (down R N) (order H p) (order H (p-1)) := by
  intro x hx
  obtain ⟨k,hk⟩ := hx.1
  refine ⟨⟨k,fun i hi => by rw [down_apply,hk _ (by omega),smul_zero]⟩,fun i => ?_⟩
  rw [down_apply,← Nat.cast_smul_eq_nsmul R]
  exact Submodule.smul_mem _ _ (H.increasing (by omega) (hx.2 (i+1)))

theorem target_order (g : R) (p : ℤ) : Set.MapsTo (target (N := N) g) (order H p) (order H p) := by
  intro x hx
  exact Submodule.sub_mem _ (Submodule.smul_mem _ g hx)
    (order_mono H (sub_le_self p zero_le_one) (down_order H p hx))

variable {E : EulerOp R N} (D : Normal E)
  (hd : ∀ p, Set.MapsTo D.deriv (H.F p) (H.F (p+1)))

include hd in
theorem along_order (p : ℤ) : Set.MapsTo (along D) (order H (p-1)) (order H p) := by
  intro x hx
  obtain ⟨k,hk⟩ := hx.1
  rw [along_apply]
  apply Submodule.sub_mem
  · exact ⟨⟨k,fun i hi => by rw [point_apply,hk i hi,map_zero]⟩,
      fun i => H.increasing (by omega) (hd _ (hx.2 i))⟩
  · refine ⟨⟨k+1,fun i hi => ?_⟩,fun i => ?_⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact hk j (by omega)
    · cases i with
      | zero => exact Submodule.zero_mem _
      | succ j => exact H.increasing (by omega) (hx.2 j)

include hd in
theorem trim_order (p : ℤ) (k : ℕ) : Set.MapsTo (trim D k) (order H p) (order H p) :=
  fun _ hx => (order H p).add_mem hx ((order H p).smul_mem _ (along_order H D hd p (down_order H p hx)))

end Jets

end Order

end
end SharpPeriods.Specialization
