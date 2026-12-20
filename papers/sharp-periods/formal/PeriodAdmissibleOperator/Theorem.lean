module

public import PeriodAdmissibleOperator.Criterion
public import PeriodAdmissibleOperator.Maps

@[expose] public section

/-!
# Relative monodromy for a quasi-unipotent automorphism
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

structure Result (T : Module.End K V) (W : Fin (l+1) → Submodule K V)
    (c : Fin l → ℤ) (n e : ℕ) : Prop where
  nilpotent : (monodromy n e T)^n=0
  solution : (∃! M,Relative (monodromy n e T) W c M) ↔ Passes (T^e-1) W c n
  exact : ∀ M, Relative (monodromy n e T) W c M ↔
    Passes (T^e-1) W c n ∧ M=candidate (T^e-1) W c
  transport : Passes (T^e-1) W c n → ∀ k,
    (candidate (T^e-1) W c k).map T = candidate (T^e-1) W c k
  difference : ∀ M,Relative (monodromy n e T) W c M ↔ Relative (T^e-1) W c M
  ramification : ∀ a m b : ℕ,a≠0 → b≠0 → ((T^a)^b-1)^m=0 →
    ∀ M,Relative (monodromy m b (T^a)) W c M ↔ Relative (monodromy n e T) W c M
  opposite : ∀ U : Module.End K V,U*T=1 → ∀ M,
    Relative (monodromy n e U) W c M ↔ Relative (monodromy n e T) W c M

theorem result (h : Chain A W c) (he : e≠0) (hn : (A^e-1)^n=0) : Result A W c n e :=
  ⟨nil hn,solution h he hn,criterion h he hn,strict h he hn,fun _ => monodromy_iff he hn,
    fun _ _ _ ha hb g _ => ramify he hb ha hn g,fun _ hi _ => reverse hn hi⟩

structure Claims : Prop where
  criterion : ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [CharZero K]
    {l n e : ℕ} {A : Module.End K V} {W : Fin (l+1) → Submodule K V} {c : Fin l → ℤ},
    Chain A W c → e≠0 → (A^e-1)^n=0 → Result A W c n e
  functorial : ∀ {K L V Z : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    [AddCommGroup V] [AddCommGroup Z] [Module K V] [Module L Z]
    {A : Module.End K V} {B : Module.End L Z} (f : V →+ Z), (∀ v,B (f v)=f (A v)) →
    ∀ n e v,monodromy n e B (f v)=f (monodromy n e A v)

theorem verified : Claims := ⟨fun h e n => result h e n,fun f h => maps f h⟩


end SharpPeriods.AdmissibleOperator
