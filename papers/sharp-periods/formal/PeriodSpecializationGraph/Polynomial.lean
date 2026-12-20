module

public import PeriodAlgebraicBundleNode.Images
public import PeriodSpecializationCanonical.Theorem
public import PeriodWeylExtension.Theorem

@[expose] public section

/-!
# Growth under a polynomial extension or closed coordinate embedding
-/

namespace SharpPeriods.SpecializationGraph

open Set Function AlgebraicBundleGrowth AlgebraicBundleShear AlgebraicBundleNode WeylExtension SpecializationCanonical

set_option autoImplicit false

noncomputable section

/-!
## The Bernstein tower of a normal polynomial variable
-/

section vSeries

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

variable (S : Submodule K M)
abbrev basis (k : ℕ) : M →ₗ[K] Coeff M := Finsupp.lsingle k

def span : ℕ → Submodule K (Coeff M)
  | 0 => ⊥
  | k+1 => span k ⊔ S.map (basis k)

theorem span_le (k : ℕ) {T : Submodule K (Coeff M)} :
    span S k ≤ T ↔ ∀ j < k, S.map (basis j) ≤ T := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    rw [span,sup_le_iff,ih]
    refine ⟨fun h j hj => ?_,fun h => ⟨fun i hi => h i (by omega),h k (by omega)⟩⟩
    rcases (show j ≤ k by omega).eq_or_lt with rfl | he
    · exact h.2
    exact h.1 _ he

theorem into {k j : ℕ} (h : j < k) : S.map (basis j) ≤ span S k :=
  (span_le _ _).mp le_rfl j h

variable [Module.Finite K S]

instance (k : ℕ) : Module.Finite K (span S k) := by
  induction k with
  | zero => rw [span]; infer_instance
  | succ k ih => rw [span]; infer_instance

theorem bound (k : ℕ) : Module.finrank K (span S k) ≤ Module.finrank K S * k := by
  induction k with
  | zero => rw [span,finrank_bot]; simp
  | succ k ih =>
    rw [span,Nat.mul_succ]
    have hg := Tower.rank (basis k) S
    have hv := Submodule.finrank_sup_add_finrank_inf_eq (span S k) (S.map (basis k))
    omega

end vSeries

/-!
## Growth under a polynomial extension or closed coordinate embedding
-/

section vPolynomial

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} (P : Weyl K n M)

variable (V : Tower K M)

def tower : Tower K (Coeff M) where
  F k := span (V.F k) (k+1)
  mono _ _ h := (span_le _ _).mpr fun j hj =>
    (Submodule.map_mono (V.mono h)).trans (into _ (by omega))
  finite k := by have := V.finite k; infer_instance

theorem piece {k j : ℕ} (hj : j ≤ k) {v : M} (hv : v ∈ V.F k) :
    Finsupp.single j v ∈ (tower V).F k := into _ (show j < k+1 by omega) ⟨v,hv,rfl⟩

theorem exhausts (h : V.Exhausts) : (tower V).Exhausts := by
  let T := tower V
  intro v
  apply (Submodule.mem_iSup_of_directed _ T.mono.directed_le).mp
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add v w h g => exact Submodule.add_mem _ h g
  | single j v =>
    obtain ⟨k,hk⟩ := h v
    exact (le_iSup T.F (k+j)) (piece V (by omega) (V.mono (by omega) hk))

theorem acts (h : V.Acts P.action) (b : Bool) : (tower V).Acts (extend P b).action := by
  intro s k
  change span _ (k+1) ≤ ((tower V).F (k+1)).comap ((extend P b).action s)
  refine (span_le _ _).mpr fun j hj => ?_
  rintro _ ⟨v,hv,rfl⟩
  change (extend P b).action s (Finsupp.single j v) ∈ (tower V).F (k+1)
  have ht : v ∈ V.F (k+1) := V.mono (Nat.le_succ k) hv
  have hu : up K M (Finsupp.single j v) ∈ (tower V).F (k+1) := by
    rw [up_single]; exact piece V (by omega) ht
  have hd : down K M (Finsupp.single j v) ∈ (tower V).F (k+1) := by
    rw [down_single]; exact Submodule.smul_mem _ _ (piece V (by omega) ht)
  rcases cases_symbol b s with rfl | rfl | ⟨i,rfl⟩
  · cases b
    · exact hd
    exact Submodule.neg_mem _ hd
  · cases b <;> exact hu
  rw [action_tail,lift_single]
  exact piece V (by omega) (h i k v hv)

theorem growth (b : Bool) (h : P.Holonomic) : (extend P b).Holonomic := by
  obtain ⟨V,C,he,ha,hb⟩ := h
  refine ⟨tower V,C,exhausts V he,acts P V ha b,fun k => ?_⟩
  rw [pow_succ,← mul_assoc]
  exact (bound (V.F k) (k+1)).trans (Nat.mul_le_mul_right _ (hb k))

theorem extension (b : Bool) (h : Regular P) : Regular (extend P b) :=
  ⟨WeylExtension.criterion P b h.criterion,growth P b h.holonomic⟩

end vPolynomial

end
end SharpPeriods.SpecializationGraph
