module

public import PeriodSlots.Size
public import PeriodSlots.Compose

@[expose] public section

/-!
# Replacing polynomial placeholders inside arbitrary template expressions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

variable {L h d n s b a k : ℕ}

def plug (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n) (z : RealSpace n) :=
  Fin.append z (fun j => occurrence (d := d) σ τ j z)

theorem start : s+b+h+a+d+k+2 ≤ size s b h a d k := by
  let M := s+b+h+a+d+k+2
  change M ≤ 16*M^4
  have he : M ≤ M^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by unfold M; omega : 0 < M) (by decide : 1 ≤ 4)
  omega

theorem total_le (hc : count L h d ≤ a) :
    let M := s+b+h+a+d+k+2
    s + (M+2)*((L*nodes h d+1)*s+a) ≤ size s b h a d k := by
  intro M
  have hm : 2 ≤ M := by unfold M; omega
  have ha : a ≤ M := by unfold M; omega
  have hs : s ≤ M := by unfold M; omega
  have hh : h+2 ≤ M := by unfold M; omega
  have he : L*nodes h d+1 ≤ 3*M^2+1 := by
    have he := (count_nodes hc).trans (Nat.mul_le_mul ha (by omega : 3*h+6 ≤ 3*M))
    nlinarith only [he]
  change _ ≤ 16*M^4
  calc
    _ ≤ M + (2*M)*((3*M^2+1)*M+M) :=
      Nat.add_le_add hs (Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul he hs) ha))
    _ ≤ 16*M^4 := by
      have hp := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 1 ≤ 4)
      have hq := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 2 ≤ 4)
      nlinarith only [hp,hq]

theorem substitutions (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n) :
    ∃ g : Fin (n+L) → PolynomialTree n, (∀ i, Tree.allowed (g i)) ∧
      (∀ i, (g i).nodes ≤ L*nodes h d+1) ∧ (∀ i, (g i).exponent ≤ d) ∧
      ∀ z, (fun i => eval z (g i).poly) = plug (d := d) σ τ z := by
  choose p hp he hv ht using represented σ τ
  let g := Fin.append PolynomialTree.var p
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [g,Fin.append_left,Tree.allowed]
    · simpa only [g,Fin.append_right] using hp j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [g,Fin.append_left,PolynomialTree.nodes]; omega
    · rw [show g (Fin.natAdd _ j) = p j from Fin.append_right _ _ _]
      have hm := Nat.le_mul_of_pos_left (nodes h d) (show 0 < L by have := j.isLt; omega)
      exact (hv j).trans (hm.trans (Nat.le_succ _))
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [g,Fin.append_left,PolynomialTree.exponent,Nat.zero_le]
    · simpa only [g,Fin.append_right] using he j
  · intro z
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [g,plug,Fin.append_left,PolynomialTree.poly,eval_X]
    · simpa only [g,plug,Fin.append_right] using ht j z

end SharpPeriods.Slots
