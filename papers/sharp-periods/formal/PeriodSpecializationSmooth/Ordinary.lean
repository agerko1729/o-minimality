module

public import PeriodSpecialization.Graph

@[expose] public section

/-!
# The first positive nearby grade of a finite ordinary module
-/

namespace SharpPeriods.SpecializationSmooth

open SharpPeriods.Lattice Nearby Specialization Submodule Function

set_option autoImplicit false

noncomputable section

/-!
## Rigidity of rational specialization for an ordinary connection
-/

section Levels

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]

def level (m j : ℕ) : ℚ := 1 - (j:ℚ) / m

theorem level_succ {m : ℕ} (hm : 0 < m) (j : ℕ) :
    level m (j+1) < 1 ∧ level m j ≤ level m (j+1) + 1 := by
  have h : 0 < (m:ℚ) := Nat.cast_pos.mpr hm
  constructor
  · exact sub_lt_self _ (div_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) h)
  · have hu : (1:ℚ) / m ≤ 1 := (div_le_one h).mpr (Nat.one_le_cast.mpr hm)
    unfold level
    rw [Nat.cast_add,Nat.cast_one,add_div,sub_add_eq_sub_sub]
    exact (sub_add_cancel _ _).symm.le.trans (add_le_add_right hu _)

/-- The discreteness needed to approach the grade 1 from below. -/
structure Steps (V : ℚ → Submodule R N) where
  m : ℕ
  positive : 0 < m
  next : ∀ j b, level m (j+1) < b → V b ≤ V (level m j)

variable {E : EulerOp R N} (F : Filtered E) (d : Normal E)

theorem reaches [Module.Finite R N] (S : Steps F.V) : ∃ j, F.V (level S.m j) = ⊤ := by
  obtain ⟨r,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := N)
  choose q hq using fun i => F.exhaustive (v i)
  obtain ⟨a,ha⟩ := (Set.finite_range q).bddBelow
  obtain ⟨j,hj⟩ := exists_nat_ge ((1-a)*S.m)
  have hb : level S.m j ≤ a :=
    sub_le_comm.mp ((le_div_iff₀ (Nat.cast_pos.mpr S.positive)).mpr hj)
  refine ⟨j,top_unique ?_⟩
  rw [← hv,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact F.decreasing (hb.trans (ha (Set.mem_range_self i))) (hq i)

include d in
theorem recover {a b : ℚ} (ha : a ≠ 1) (hb : b ≤ a+1) (ht : F.V a = ⊤)
    {x : N} (j : ℕ) (hj : (E.step (a-1))^[j] x ∈ F.V b) : x ∈ F.V b := by
  induction j generalizing x with
  | zero => exact hj
  | succ j ih =>
    rw [iterate_succ_apply] at hj
    have hs := ih hj
    have he : E.op x ∈ F.V b := by
      rw [d.euler]
      exact F.decreasing hb (F.shift a (lower_mem _ _ (ht.symm ▸ mem_top)))
    have hr := (F.V b).sub_mem he hs
    rw [EulerOp.apply_step,sub_sub_cancel] at hr
    have hq := (F.V b).smul_mem (E.constants (a-1)⁻¹) hr
    rwa [smul_smul,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ha),map_one,one_smul] at hq

end Levels

/-!
## The first positive nearby grade of a finite ordinary module
-/

section Constant

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
  {E : EulerOp R N} (F : Filtered E) (d : Normal E) (S : Steps F.V)

include d S in
theorem ordinary [Module.Finite R N] : F.V 1 = ⊤ := by
  obtain ⟨j,hj⟩ := reaches F S
  induction j with
  | zero => simpa only [level,Nat.cast_zero,zero_div,sub_zero] using hj
  | succ j ih =>
    apply ih
    apply top_unique
    intro x _
    obtain ⟨k,b,hb,hk⟩ := F.nil _ x (hj.symm ▸ mem_top)
    obtain ⟨ha,he⟩ := level_succ S.positive j
    exact recover F d ha.ne he hj k (S.next j b hb hk)

theorem upper {b : ℚ} (hb : 1 < b) : F.V b ≤ lower ⊤ E.t := by
  rw [← sub_add_cancel b 1,F.toStrict.positive_shift (sub_pos.mpr hb)]
  exact map_mono le_top

theorem above_one (hs : F.V 1 = ⊤) :
    ∀ x, (∃ b : ℚ, 1 < b ∧ x ∈ F.V b) ↔ x ∈ lower ⊤ E.t := by
  intro x
  constructor
  · rintro ⟨b,hb,h⟩
    exact upper F hb h
  · intro h
    refine ⟨1+1,lt_add_one _,?_⟩
    exact F.shift 1 (hs.symm ▸ h)

variable (G : Graph E) (h : G.Admissible) (jumps : Steps G.V)

include h jumps in
theorem source_top [Module.Finite R N] : G.source 1 = ⊤ :=
  ordinary (G.filtered h) G.D
    ⟨jumps.m,jumps.positive,fun j b hb => comap_mono (jumps.next j b hb)⟩

end Constant

end
end SharpPeriods.SpecializationSmooth
