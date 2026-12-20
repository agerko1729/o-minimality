module

public import PeriodAdmissibleWeights.Criterion

@[expose] public section

/-!
# A finite existence criterion for relative monodromy
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open RelativeMonodromy (Relative)

structure Result {l n : ℕ} (N : Module.End R V) (W : Fin (l+1) → Submodule R V) (c : Fin l → ℤ) : Prop where
  finite : ∀ (i : Fin l) k,tower N W c i.succ k =
    ⨆ j : Fin n,term N (W i.succ) (c i) (tower N W c i.castSucc) k j
  unique : (∃! H,Relative N W c H) ↔ Passes N W c n
  formula : ∀ H, Relative N W c H ↔ Passes N W c n ∧ H = candidate N W c
  restriction : ∀ H, Relative N W c H → ∀ j, tower N W c j = fun k => W j ⊓ H k
  failure : (¬ ∃ H, Relative N W c H) ↔
    ∃ (i : Fin l) (r : ℕ) (v : V), 0<r ∧ r<n ∧ v ∈ W i.succ ∧
      (N^r) v ∈ W i.castSucc ∧
      (N^r) v ∉ tower N W c i.castSucc (c i-r-1) ⊔ (W i.castSucc).map (N^r)

theorem result {l n : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
    (h : Chain N W c) (hn : N^n=0) : Result (n:=n) N W c :=
  ⟨finite n hn,existence h hn,exact_formula h hn,fun _ e => reconstructed e h hn,obstruction h hn⟩

structure Claims : Prop where
  criterion : ∀ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {l n : ℕ}
    {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ},
    Chain N W c → N^n=0 → Result (n:=n) N W c
  maps : ∀ {R S V Z : Type} [CommRing R] [AddCommGroup V] [Module R V] [CommRing S]
    [AddCommGroup Z] [Module S Z] {l : ℕ} {N : Module.End R V} {L : Module.End S Z}
    {W : Fin (l+1) → Submodule R V} {U : Fin (l+1) → Submodule S Z} (c : Fin l → ℤ)
    (f : V →+ Z), (∀ v,L (f v)=f (N v)) → (∀ i,MapsTo f (W i) (U i)) →
    ∀ j k,MapsTo f (tower N W c j k) (tower L U c j k)

theorem verified : Claims := ⟨@result,fun c f e h => natural f e c h⟩

end SharpPeriods.AdmissibleWeights
