module

public import PeriodAdmissibleOperator.Stable

@[expose] public section

/-!
# A finite test on the original monodromy matrices
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open RelativeMonodromy (Relative Stable upper lower)

variable {l : ℕ} {W : Fin (l+1) → Submodule K V} {c : Fin l → ℤ}
  {H : ℤ → Submodule K V} {A B : Module.End K V} {q : K}
open AdmissibleWeights (Chain Passes candidate)
variable [CharZero K] {n e : ℕ}

/-- Test relative monodromy using only integer powers and
submodule operations, without computing a logarithm. -/
theorem criterion (h : Chain A W c) (he : e ≠ 0) (hn : (A^e-1)^n=0) (L : ℤ → Submodule K V) :
    Relative (monodromy n e A) W c L ↔
      Passes (A^e-1) W c n ∧ L = candidate (A^e-1) W c :=
  (monodromy_iff he hn).trans (AdmissibleWeights.exact_formula (chain_diff h e) hn _)

theorem solution (h : Chain A W c) (he : e ≠ 0) (hn : (A^e-1)^n=0) :
    (∃! L, Relative (monodromy n e A) W c L) ↔ Passes (A^e-1) W c n := by
  simp_rw [monodromy_iff he hn]
  exact AdmissibleWeights.existence (chain_diff h e) hn

theorem common (h : Chain A W c) (he : e ≠ 0) (hn : (A^e-1)^n=0)
    (ht : Passes (A^e-1) W c n) :
    candidate (A^e-1) W c = candidate (monodromy n e A) W c :=
  ((AdmissibleWeights.exact_formula (chain h n e) (nil hn) _).mp
    ((criterion h he hn _).mpr ⟨ht,rfl⟩)).2

omit [CharZero K] in
theorem invariant_eq (he : e ≠ 0) (hn : (A^e-1)^n=0) (U : Submodule K V) (h : MapsTo A U U) :
    U.map A = U := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr h) ?_
  have p (d : ℕ) (v : V) (hv : v ∈ U) (hd : ((A^e-1)^d) v = 0) : v ∈ U.map A := by
    induction d generalizing v with
    | zero =>
      have : v=0 := hd
      rw [this]
      exact Submodule.zero_mem _
    | succ d ih =>
      rw [pow_succ, Module.End.mul_apply] at hd
      have hk : (A^e) v ∈ U.map A := by
        rw [show e=e-1+1 by omega, pow_succ']
        exact ⟨_,AdmissibleWeights.Layer.stable_power h _ hv,rfl⟩
      have hq := ih _ (U.sub_mem (AdmissibleWeights.Layer.stable_power h e hv) hv) hd
      simpa only [sub_sub_cancel] using (U.map A).sub_mem hk hq
  exact fun v hv => p n v hv (by rw [hn,LinearMap.zero_apply])

theorem strict (h : Chain A W c) (he : e ≠ 0) (hn : (A^e-1)^n=0)
    (ht : Passes (A^e-1) W c n) (k : ℤ) :
    (candidate (A^e-1) W c k).map A = candidate (A^e-1) W c k :=
  invariant_eq he hn _ (invariant h ((criterion h he hn _).mpr ⟨ht,rfl⟩) k)

end SharpPeriods.AdmissibleOperator
