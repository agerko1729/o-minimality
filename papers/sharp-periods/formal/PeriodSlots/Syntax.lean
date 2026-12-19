module

public import PeriodDomains.Syntax

@[expose] public section

/-!
# Polynomial syntax using only zero, one and indexed variables
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

variable {n d c : ℕ}

namespace Tree

/-- Numerical coefficients are variables of the template. -/
def allowed : PolynomialTree n → Prop
  | .const x => x = 0 ∨ x = 1
  | .var _ => True
  | .neg p | .pow p _ => allowed p
  | .add p q | .sub p q | .mul p q => allowed p ∧ allowed q

/-- One node per operation, a sign and digit for a constant,
and binary digits for the variable indices and powers. -/
def written : PolynomialTree n → ℕ
  | .const _ => 3
  | .var i => 2 + Nat.log 2 (i.val+1)
  | .neg p => 1 + written p
  | .pow p k => 2 + Nat.log 2 k + written p
  | .add p q | .sub p q | .mul p q => 1 + written p + written q

theorem written_le {M : ℕ} (hn : n ≤ M) (hM : 2 ≤ M) (p : PolynomialTree n) (he : p.exponent ≤ M) :
    written p ≤ (M+2)*p.nodes := by
  induction p with
  | const => simp only [written,PolynomialTree.nodes,mul_one]; omega
  | var i =>
    have := Nat.log_le_self 2 (i.val+1)
    simp only [written,PolynomialTree.nodes,mul_one]
    have := i.isLt
    omega
  | neg p ih =>
    have := ih he
    simp only [written,PolynomialTree.nodes,mul_add,mul_one]
    omega
  | pow p k ih =>
    obtain ⟨hp,hk⟩ := max_le_iff.mp he
    have := ih hp
    have := Nat.log_le_self 2 k
    simp only [written,PolynomialTree.nodes,mul_add,mul_one]
    omega
  | add p q ih ih' | sub p q ih ih' | mul p q ih ih' =>
    obtain ⟨hp,hq⟩ := max_le_iff.mp he
    have := ih hp
    have := ih' hq
    simp only [written,PolynomialTree.nodes,mul_add,mul_one]
    omega

def Represents (f : RealSpace n → ℝ) (d c : ℕ) :=
  ∃ p : PolynomialTree n, allowed p ∧ p.exponent ≤ d ∧ p.nodes ≤ c ∧ ∀ x, eval x p.poly = f x

namespace Represents

variable {f g : RealSpace n → ℝ} {v w : ℕ}

theorem coord (i : Fin n) : Represents (fun x => x i) d 1 :=
  ⟨.var i,trivial,Nat.zero_le _,le_rfl,fun _ => eval_X i⟩

theorem power (i : Fin n) (j : ℕ) (hj : j ≤ d) : Represents (fun x => x i ^ j) d 2 :=
  ⟨.pow (.var i) j,trivial,max_le (Nat.zero_le _) hj,le_rfl,fun _ => by simp [PolynomialTree.poly]⟩

theorem mul (hf : Represents f d v) (hg : Represents g d w) :
    Represents (fun x => f x*g x) d (v+w+1) := by
  obtain ⟨p,ha,hb,hc,hd⟩ := hf
  obtain ⟨q,he,hf',hg',hh⟩ := hg
  exact ⟨.mul p q,⟨ha,he⟩,max_le hb hf',Nat.add_le_add_right (Nat.add_le_add hc hg') _,
    fun _ => by simp only [PolynomialTree.poly,map_mul,hd,hh]⟩

theorem add (hf : Represents f d v) (hg : Represents g d w) :
    Represents (fun x => f x+g x) d (v+w+1) := by
  obtain ⟨p,ha,hb,hc,hd⟩ := hf
  obtain ⟨q,he,hf',hg',hh⟩ := hg
  exact ⟨.add p q,⟨ha,he⟩,max_le hb hf',Nat.add_le_add_right (Nat.add_le_add hc hg') _,
    fun _ => by simp only [PolynomialTree.poly,map_add,hd,hh]⟩

end Represents
end Tree

end SharpPeriods.Slots
