module

public import PeriodAdmissibleGraded.Levels
public import PeriodAdmissibleWeights.Primitive

@[expose] public section

/-!
# Monodromy acting trivially on the weight grades
-/

noncomputable section

namespace SharpPeriods.AdmissibleGraded

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open RelativeMonodromy (Relative upper lower)
open AdmissibleWeights

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
  (h : Chain N W c)

include h

theorem relative (hd : Drops N W c) : Relative N W c (level W c) := by
  refine ⟨rising W c,floor W c,ceiling h,h.stable,movement N W c hd,?_,?_⟩
  · intro i r v hv he
    by_cases hr : r=0
    · subst r; simpa using he
    exact (show level W c _ ≤ _ from le_sup_right) (inside W c i _ (by omega) hv.1)
  intro i r v hv
  by_cases hr : r=0
  · subst r;exact ⟨v,by simpa using hv,by simp⟩
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [map_zero,zero_sub]
  exact (show W i.castSucc ≤ _ from le_sup_left) ((W _).neg_mem (under h i _ (by omega) hv.2))

variable {H : ℤ → Submodule R V} (e : Relative N W c H) (g : Trivial N W)
include e g

theorem above (k : ℤ) : level W c k ≤ H k := by
  have le (j : Fin (l+1)) (hc : ∀ i : Fin l, i.succ ≤ j → c i ≤ k) : W j ≤ H k := by
    induction j using Fin.induction with
    | zero => rw [h.first];exact bot_le
    | succ i ih =>
      have ha := ih (fun b hb => hc b (hb.trans (Fin.castSucc_le_succ i)))
      intro x hx
      have t := killed e h i 1 hx (by simpa using g i hx)
      simp only [Nat.cast_one,add_sub_cancel_right] at t
      exact (sup_le ha (e.monotone (hc _ le_rfl))) t
  exact iSup_le fun i => iSup_le fun hi => le _ fun _ hj => (h.centers (Fin.succ_le_succ_iff.mp hj)).trans hi

theorem below (k : ℤ) : H k ≤ level W c k := by
  have le (j : Fin (l+1)) : W j ⊓ H k ≤ level W c k := by
    induction j using Fin.induction with
    | zero => rw [h.first,bot_inf_eq];exact bot_le
    | succ i ih =>
      by_cases hc : c i ≤ k
      · exact inf_le_left.trans (inside W c _ _ hc)
      intro x hx
      obtain ⟨v,hv,he⟩ := lift_below e h i 1 (by omega : k+↑(1:ℕ) ≤ c i) hx
      have hv' : (N^1) v ∈ W i.castSucc := by simpa using g i hv.1
      have hx' : x ∈ W i.castSucc := by simpa only [sub_add_cancel] using (W _).add_mem he hv'
      exact ih ⟨hx',hx.2⟩
  simpa only [h.last,top_inf_eq] using le (Fin.last l)

/-- For zero graded monodromy, the relative filtration must be the
original integer-indexed weight filtration. -/
theorem identical : H = level W c := funext fun k => le_antisymm (below h e g k) (above h e g k)

theorem drops : Drops N W c := by
  have hh := identical h e g
  rw [hh] at e
  exact fun i _ hv => e.move _ (inside W c i _ le_rfl hv)

end SharpPeriods.AdmissibleGraded
