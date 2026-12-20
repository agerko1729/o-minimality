module

public import PeriodKashiwaraNumbers.Symmetry

@[expose] public section

/-!
# Symmetry on each original weight quotient without a split monodromy action
-/

noncomputable section

namespace SharpPeriods.KashiwaraNumbers

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]
open KashiwaraLimit (Shift Horizontal grade restrict flags)
open Module (finrank)
variable [FiniteDimensional ℂ V]

variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
open AdmissibleWeights (Chain)
open RelativeMonodromy (Relative)
variable {l : ℕ} {W : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ}
  (t : Chain N W c) (m : Relative N W c M)

variable (i : Fin l)
include t m
omit [FiniteDimensional ℂ V] in
theorem graded_action : Lefschetz N (grade M (W i.castSucc) (W i.succ)) (c i) := by
  have q := t.weights (Fin.castSucc_le_succ i)
  refine ⟨KashiwaraLimit.surjective t m i,fun r x hx e => ?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  have b : (N^r) v∈RelativeMonodromy.lower W M i (c i-r) := by
    have j : grade M (W i.castSucc) (W i.succ) (c i-r-1)≤RelativeMonodromy.lower W M i (c i-r) :=
      sup_le_sup_left inf_le_right _
    rw [map_add] at e
    rw [← add_sub_cancel_left ((N^r) u) ((N^r) v)]
    exact Submodule.sub_mem _ (j e) (Submodule.mem_sup_left (KashiwaraLimit.stable (t.stable _) r hu))
  rw [grade,KashiwaraLimit.restrict,inf_comm,← sup_inf_assoc_of_le _ q]
  exact ⟨Submodule.add_mem _ (Submodule.mem_sup_left hu) (m.injective i r v hv b),(W _).add_mem (q hu) hv.1⟩

omit t m in
theorem unsaturate {L U : Submodule ℂ V} (v : L≤U) (s : Bool) (p : ℤ) :
    jump L U ((flags X L U).flag s p)=jump L U (X.flag s p) := by
  have b : L≤(flags X L U).flag s p := le_sup_left
  have c : (flags X L U).flag s p≤U := sup_le v inf_le_left
  rw [jump,inf_eq_left.mpr c,inf_eq_right.mpr b,show dim ((flags X L U).flag s p)=_ from grade_dim L U _ v]
  omega

theorem original (f : Horizontal X N) (g : KashiwaraLimit.Graded X W M) :
    Symmetric X (W i.castSucc) (W i.succ) (c i) := by
  let L := W i.castSucc
  let U := W i.succ
  have v : L≤U := t.weights (Fin.castSucc_le_succ i)
  let A := grade M L U
  have inc : Monotone A := fun _ _ e => sup_le_sup_left (inf_le_inf_left _ (m.monotone e)) _
  obtain ⟨a,ha⟩ := m.first
  obtain ⟨b,hb⟩ := m.last
  have j (q : ℤ) (d : q≤a) : A q=L := by
    have n := bot_unique ((m.monotone d).trans ha.le)
    simp [A,grade,KashiwaraLimit.restrict,n]
  have k (q : ℤ) (d : b≤q) : A q=U := by
    have n := top_unique (hb.ge.trans (m.monotone d))
    simp [A,grade,KashiwaraLimit.restrict,n,sup_eq_right.mpr v]
  have h : Symmetric (flags X L U) L U (c i) := symmetry inc ((show Shift N M 2 from m.move).grade (t.stable _) (t.stable _))
    (f.flags (t.stable _) (t.stable _)) (g i) (graded_action t m i) ⟨a,j⟩ ⟨b,k⟩
  intro s p
  simpa only [unsaturate v] using h s p


end SharpPeriods.KashiwaraNumbers
