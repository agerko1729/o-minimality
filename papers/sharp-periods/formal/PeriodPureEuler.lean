module

public import PeriodPureEuler.Restriction

@[expose] public section

/-! # The exterior Euler sequence of projective space. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists

structure Claims : Prop where
  exactSequence : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (S : Face ι) (n : ℕ),
    Injective (upper S (n+1)) ∧ Exact (upper S (n+1)) (lower S n) ∧ Surjective (lower S n)
  euler : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (S : Face ι) (n : ℕ) (z : ambient S (n+1)),
    inc S n (lower S n z) = contract S (n+1) z.val
  natural : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (S T : Face ι) (h : S ≤ T) (n : ℕ),
    (∀x,onH h n (upper S n x) = upper T n (onR h n x)) ∧
    (∀x,lower T n (onH h (n+1) x) = onR h n (lower S n x))
  length : ∀ (ι : Type) [Fintype ι] (S : Face ι) (n : ℕ), Fintype.card ι ≤ n → Subsingleton (R S n)

theorem verified : Claims where
  exactSequence _ _ _ S n := ⟨inj S _,sequence S n,surj S n⟩
  euler _ _ _ S n := lower_at S n
  natural _ _ _ _ _ h n := ⟨up h n,down h n⟩
  length _ _ S n := vanish S n
end SharpPeriods.PureEuler
