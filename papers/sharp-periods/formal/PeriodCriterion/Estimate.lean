module

public import PeriodCriterion.Truncate
public import PeriodCriterion.Levels
public import SharpLN.ArityCosts

@[expose] public section

/-!
# The regular-zero bound controls every compact source
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Arity Set

def sourcePower (e : ℕ → ℕ) (F : ℕ) :=
  ((F+1)*(F+1)+2*F+4)*e (F+1)+1

theorem sourcePower_primrec {e : ℕ → ℕ} (pe : Primrec e) : Primrec (sourcePower e) := by
  exact Primrec.succ.comp (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp .succ .succ) (Primrec.nat_mul.comp (.const _) .id)) (.const _))
    (pe.comp .succ))

theorem sourcePower_mono {e : ℕ → ℕ} (he : Monotone e) : Monotone (sourcePower e) := by
  intro i j hj
  have h := Nat.succ_le_succ hj
  exact Nat.succ_le_succ (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul_left 2 hj)) 4) (he h))

theorem degree_absorb {n F D : ℕ} (hn : n ≤ F) (b : ℕ) :
    2*D^2+2*n+b+2 ≤ (D+2)^(b+2*F+4) := by
  calc
    _ ≤ (b+2*F+2+1)*(D+2)^2 := by
      have h₁ : 4 ≤ (D+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ D+2) 2
      have h₂ := Nat.mul_le_mul_left (b+2*F) (show 1 ≤ (D+2)^2 by omega)
      have h₃ := Nat.pow_le_pow_left (show D ≤ D+2 by omega) 2
      rw [show b+2*F+2+1 = (b+2*F)+3 by omega,add_mul]
      omega
    _ ≤ (D+2)^(b+2*F+2)*(D+2)^2 := Nat.mul_le_mul_right _ (index_le_power (by omega) _)
    _ = _ := by rw [← pow_add]

theorem estimate {C : Family} {e : ℕ → ℕ} (he : ZeroBound C e) :
    SourceEstimate (ListBlocks C) (sourcePower e) := by
  intro m X F D hX
  obtain ⟨n,P,T,b,r,hn,hP,hb,hr,⟨A⟩,hT,hx⟩ := source_product hX
  have h := sign_count A (he (F+1) (by omega) _ _ _ _ _ hP hb hr) hT hx
  refine h.trans (Nat.cast_le.mpr ?_)
  rw [sourcePower,pow_succ (D+2),pow_mul,mul_comm (D+1)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (degree_absorb hn _) _) (by omega)

end SharpPeriods.Criterion
