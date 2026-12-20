module

public import PeriodAdmissibleWeights.Compatible
public import PeriodRelativeMonodromy

@[expose] public section

/-!
# Existence of the relative filtration when the tests hold
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
  (h : Chain N W c) {n : ℕ} (hn : N^n=0) (ht : Passes N W c n)

namespace Chain

include h hn ht

theorem relative : RelativeMonodromy.Relative N W c (candidate N W c) := by
  obtain ⟨d,a⟩ := h.final_layer hn ht
  refine ⟨a.mono,a.low,a.high,h.stable,a.move,?_,?_⟩
  · intro i r v hv he
    apply (h.quotient hn ht i _ hv.1).mpr
    have hw := Layer.stable_power (h.stable _) r hv.1
    have hu := (h.quotient hn ht i _ hw).mp he
    rw [succ] at hu ⊢
    exact (h.layer hn ht i).recover (h.tests hn ht i) r hv.1 hu
  intro i r v hv
  rw [RelativeMonodromy.upper, h.restriction hn ht, succ] at hv
  obtain ⟨w,hw,he⟩ := (h.layer hn ht i).preimage (c i-r) r (by omega)
    ((show step N _ _ _ _ ≤ _ from le_sup_right) hv)
  rw [show c i-(r:ℤ)+2*r=c i+r by omega,← succ,← h.restriction hn ht] at hw
  refine ⟨w,hw,?_⟩
  apply (show W i.castSucc ≤ _ from le_sup_left)
  simpa only [neg_sub] using (W _).neg_mem he

end Chain

end SharpPeriods.AdmissibleWeights
