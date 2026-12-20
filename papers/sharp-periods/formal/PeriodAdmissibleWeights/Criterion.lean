module

public import PeriodAdmissibleWeights.Recover
public import PeriodAdmissibleWeights.Covariance

@[expose] public section

/-!
# The exact finite criterion and an obstruction witness
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open RelativeMonodromy (Relative)

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
  (h : Chain N W c) {n : ℕ} (hn : N^n=0)

include h hn

/-- Necessary and sufficient inclusions between subspaces formed
from the input weights and the operator. -/
theorem criterion : (∃ H, Relative N W c H) ↔ Passes N W c n :=
  ⟨fun ⟨_,e⟩ => passes e h hn,fun t => ⟨_,h.relative hn t⟩⟩

theorem exact_formula (H : ℤ → Submodule R V) :
    Relative N W c H ↔ Passes N W c n ∧ H = candidate N W c := by
  constructor
  · intro e
    refine ⟨passes e h hn,?_⟩
    simp only [candidate,reconstructed e h hn,h.last,top_inf_eq]
  rintro ⟨t,rfl⟩
  exact h.relative hn t

theorem existence : (∃! H, Relative N W c H) ↔ Passes N W c n :=
  ⟨fun ⟨_,e,_⟩ => passes e h hn,fun t => ⟨_,h.relative hn t,fun _ e => ((exact_formula h hn _).mp e).2⟩⟩

omit h hn in
theorem finite (m : ℕ) (hm : N^m=0) (i : Fin l) (k : ℤ) :
    tower N W c i.succ k = ⨆ j : Fin m, term N (W i.succ) (c i) (tower N W c i.castSucc) k j := by
  rw [succ, Layer.finite hm]

/-- Failure has a witness among bounded powers of the operator. -/
theorem obstruction : (¬ ∃ H,Relative N W c H) ↔
    ∃ (i : Fin l) (r : ℕ) (v : V), 0<r ∧ r<n ∧ v ∈ W i.succ ∧
      (N^r) v ∈ W i.castSucc ∧
      (N^r) v ∉ tower N W c i.castSucc (c i-r-1) ⊔ (W i.castSucc).map (N^r) := by
  rw [criterion h hn]
  constructor
  · intro hy
    by_contra! no
    apply hy
    rintro i r hr hn' _ ⟨hb,v,hv,rfl⟩
    exact no i r v hr hn' hv hb
  rintro ⟨i,r,v,hr,hn',hv,hb,he⟩ hp
  exact he (hp i r hr hn' ⟨hb,v,hv,rfl⟩)

end SharpPeriods.AdmissibleWeights
