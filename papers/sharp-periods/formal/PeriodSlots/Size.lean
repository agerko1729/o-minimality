module

public import PeriodSlots.Occurrence

@[expose] public section

/-!
# The quartic size bound for the expansion in coefficient slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

variable {L h d n s b a k : ℕ}

def size (s b h a d k : ℕ) := 16*(s+b+h+a+d+k+2)^4

theorem le_count (L h d : ℕ) : L ≤ count L h d :=
  Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

theorem count_nodes (hc : count L h d ≤ a) : L*nodes h d + a ≤ a*(3*h+6) := by
  have hl := (le_count L h d).trans hc
  have hm := Nat.mul_le_mul_right (3*h+4) hc
  unfold count at hm
  unfold nodes
  nlinarith only [hl,hm]

theorem size_le (hc : count L h d ≤ a) :
    let M := s+b+h+a+d+k+2
    s + (M+2)*(L*nodes h d+a) ≤ size s b h a d k := by
  intro M
  have hm : 2 ≤ M := by unfold M; omega
  change s + (M+2)*(L*nodes h d+a) ≤ 16*M^4
  calc
    _ ≤ M+(2*M)*(a*(3*h+6)) :=
      Nat.add_le_add (by unfold M; omega) (Nat.mul_le_mul (by omega) (count_nodes hc))
    _ ≤ M+(2*M)*(M*(6*M)) := by gcongr <;> unfold M <;> omega
    _ ≤ 16*M^4 := by
      have hp := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 1 ≤ 4)
      have hq := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 3 ≤ 4)
      nlinarith only [hp,hq]

theorem Tree.nodes_le (u : PolynomialTree n) : u.nodes ≤ Tree.written u := by
  induction u <;> simp only [Tree.written,PolynomialTree.nodes] <;> omega

/-- The aggregate also reserves one index and a declaration
for each slot, including slots not used in the polynomials.
The remainder of the original template has cost at most s. -/
theorem expansion (hc : count L h d ≤ a) (hn : n ≤ b+a+h)
    (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n) :
    let M := s+b+h+a+d+k+2
    let N := size s b h a d k
    ∃ p : Fin L → PolynomialTree n,
      s + a*(M+2) + (∑ j, Tree.written (p j)) ≤ N ∧
      ∀ j, Tree.allowed (p j) ∧ (p j).nodes ≤ N ∧ (p j).exponent ≤ d ∧
        ∀ z, eval z (p j).poly = occurrence (d := d) σ τ j z := by
  intro M N
  choose p hp he hv ht using represented σ τ
  have hm : 2 ≤ M := by unfold M; omega
  have hn' : n ≤ M := by unfold M; omega
  have hd : d ≤ M := by unfold M; omega
  have hb (j) : Tree.written (p j) ≤ (M+2)*nodes h d :=
    (Tree.written_le hn' hm _ ((he j).trans hd)).trans (Nat.mul_le_mul_left _ (hv j))
  have hh : (∑ j, Tree.written (p j)) ≤ L*((M+2)*nodes h d) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  have hw : s + a*(M+2) + (∑ j, Tree.written (p j)) ≤ N := by
    calc
      _ ≤ s + a*(M+2) + L*((M+2)*nodes h d) := Nat.add_le_add_left hh _
      _ = s + (M+2)*(L*nodes h d+a) := by ring
      _ ≤ N := size_le hc
  refine ⟨p,hw,fun j => ⟨hp j,?_,he j,ht j⟩⟩
  have hj := Finset.single_le_sum (s := Finset.univ) (f := fun i => Tree.written (p i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Tree.nodes_le _).trans (hj.trans ((Nat.le_add_left _ _).trans hw))

end SharpPeriods.Slots
