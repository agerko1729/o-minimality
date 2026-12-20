module

public import PeriodSpecializationGraded.Filtration

@[expose] public section

/-!
# Holonomicity of the normal associated graded module
-/

namespace SharpPeriods.SpecializationGraded

open Set Function AlgebraicBundleGrowth SpecializationEuler SpecializationDixmier

set_option autoImplicit false

noncomputable section

/-!
## Rank of finite intervals in the associated graded module
-/

section gPieces

open scoped Classical
namespace Filtration
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K n M} {i : Fin n} (T : Filtration P i)
variable (A : Submodule K M) (z : ℤ)

def part := (A ⊓ T.V z).map (T.mark z)

def interval : ℕ → Submodule K T.Gr
  | 0 => ⊥
  | k+1 => interval k ⊔ T.part A (z+k)

theorem interval_le {L : Submodule K T.Gr} (k : ℕ) :
    T.interval A z k ≤ L ↔ ∀ j : ℤ, z ≤ j → j < z+k → T.part A j ≤ L := by
  induction k with
  | zero => exact ⟨fun _ _ h g => by omega,fun _ => bot_le⟩
  | succ k ih =>
    rw [interval,sup_le_iff,ih]
    refine ⟨fun h j l u => ?_,fun h => ⟨fun j l u => h j l (by omega),h _ (by omega) (by omega)⟩⟩
    by_cases g : j < z+k
    · exact h.1 j l g
    rw [show j = z+k by omega]
    exact h.2

theorem into (k : ℕ) {j : ℤ} (h : z ≤ j) (g : j < z+k) : T.part A j ≤ T.interval A z k :=
  (T.interval_le A z k).mp le_rfl j h g

variable [Module.Finite K A]
instance : Module.Finite K ↥(A ⊓ T.V z) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp inferInstance).of_le (inf_le_left : A ⊓ T.V z ≤ A))

instance : Module.Finite K (T.part A z) := by unfold part; infer_instance

instance (k : ℕ) : Module.Finite K (T.interval A z k) := by
  induction k with
  | zero => rw [interval]; infer_instance
  | succ k ih => rw [interval]; infer_instance

theorem rank : Module.finrank K (T.part A z) + Module.finrank K ↥(A ⊓ T.V (z-1)) = Module.finrank K ↥(A ⊓ T.V z) := by
  have he : A ⊓ T.V z ⊓ (T.mark z).ker = A ⊓ T.V (z-1) := by
    ext v
    exact ⟨fun h => ⟨h.1.1,(T.zero_iff h.1.2).mp h.2⟩,fun h => by
      have hv := T.mono (sub_le_self z zero_le_one) h.2
      exact ⟨⟨h.1,hv⟩,(T.zero_iff hv).mpr h.2⟩⟩
  rw [← he]
  exact Tower.rank (T.mark z) _

theorem bound (k : ℕ) :
    Module.finrank K (T.interval A z k) ≤ Module.finrank K ↥(A ⊓ T.V (z+k-1)) := by
  induction k with
  | zero => rw [interval,finrank_bot]; omega
  | succ k ih =>
    rw [interval,show z+((k+1:ℕ):ℤ)-1 = z+k by omega,← T.rank A (z+k)]
    have hv := Submodule.finrank_sup_add_finrank_inf_eq (T.interval A z k) (T.part A (z+k))
    omega
end Filtration

end gPieces

/-!
## Holonomicity of the normal associated graded module
-/

section gTower

open scoped Classical
namespace Filtration
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K n M} {i : Fin n} (T : Filtration P i)
variable (S : Tower K M)

def tower : Tower K T.Gr where
  F k := T.interval (S.F k) (-k) (2*k+1)
  finite _ := inferInstance
  mono a b h := by
    refine (T.interval_le _ _ _).mpr fun j hj hj' => ?_
    exact (Submodule.map_mono (inf_le_inf_right (T.V j) (S.mono h))).trans
      (T.into _ _ _ (by omega) (by omega))

theorem contains {k : ℕ} {j : ℤ} {v : M} (h : -(k : ℤ) ≤ j) (l : j ≤ k) (hv : v ∈ T.V j) (e : v ∈ S.F k) :
    T.mark j v ∈ (T.tower S).F k := T.into (S.F k) (-k) (2*k+1) h (by omega) ⟨v,⟨e,hv⟩,rfl⟩

theorem exhausts (h : S.Exhausts) : (T.tower S).Exhausts := by
  let V := T.tower S
  have hu : ⨆ k, V.F k = ⊤ := by
    refine T.span _ fun j v hv => ?_
    obtain ⟨k,hk⟩ := h v
    let m := k+j.natAbs
    exact le_iSup V.F m (T.contains S (k := m) (by omega) (by omega) hv (S.mono (by omega) hk))
  intro v
  exact (Submodule.mem_iSup_of_directed _ V.mono.directed_le).mp (hu.symm ▸ Submodule.mem_top)

theorem range_degree (i : Fin n) (s : Symbol n) : -1 ≤ degree i s ∧ degree i s ≤ 1 := by
  cases s <;> simp only [degree,grade,Sum.elim_inl,Sum.elim_inr] <;> split <;> omega

theorem acts (h : S.Acts P.action) : (T.tower S).Acts T.gr.action := by
  intro s k
  change (T.tower S).F k ≤ ((T.tower S).F (k+1)).comap (T.gr.action s)
  refine (T.interval_le _ _ _).mpr fun j hj hj' => ?_
  rintro _ ⟨v,⟨he,hv⟩,rfl⟩
  rw [Submodule.mem_comap,T.act_mark s hv]
  obtain ⟨hl,hr⟩ := range_degree i s
  exact T.contains S (by omega) (by omega) (T.action s j hv) (h s k v he)

theorem le_size (k : ℕ) : (T.tower S).size k ≤ S.size k :=
  (T.bound (S.F k) (-k) (2*k+1)).trans (Submodule.finrank_mono inf_le_left)

theorem holonomic (h : P.Holonomic) : T.gr.Holonomic := by
  obtain ⟨S,C,he,ha,hb⟩ := h
  exact ⟨T.tower S,C,T.exhausts S he,T.acts S ha,fun k => (T.le_size S k).trans (hb k)⟩
end Filtration

end gTower

end
end SharpPeriods.SpecializationGraded
