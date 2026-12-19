module

public import PeriodSlots.Syntax

@[expose] public section

/-!
# Replacing placeholders in a polynomial tree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

namespace Tree

variable {n m d c : ℕ} (g : Fin m → PolynomialTree n)

def replace : PolynomialTree m → PolynomialTree n
  | .const x => .const x
  | .var i => g i
  | .neg p => .neg (replace p)
  | .add p q => .add (replace p) (replace q)
  | .sub p q => .sub (replace p) (replace q)
  | .mul p q => .mul (replace p) (replace q)
  | .pow p k => .pow (replace p) k

theorem eval_replace (p : PolynomialTree m) (x : RealSpace n) :
    eval x (replace g p).poly = eval (fun i => eval x (g i).poly) p.poly := by
  induction p <;> simp_all only [replace,PolynomialTree.poly,eval_X,eval_C,map_neg,map_add,map_sub,map_mul,map_pow]

theorem allowed_replace (p : PolynomialTree m) (hp : allowed p) (h : ∀ i, allowed (g i)) :
    allowed (replace g p) := by
  induction p with
  | const => exact hp
  | var => exact h _
  | neg p ih | pow p _ ih => exact ih hp
  | add p q ih ih' | sub p q ih ih' | mul p q ih ih' => exact ⟨ih hp.1,ih' hp.2⟩

theorem exponent_replace (p : PolynomialTree m) (hp : p.exponent ≤ d) (h : ∀ i, (g i).exponent ≤ d) :
    (replace g p).exponent ≤ d := by
  induction p with
  | const => exact hp
  | var => exact h _
  | neg p ih => exact ih hp
  | pow p k ih => exact max_le (ih (max_le_iff.mp hp).1) (max_le_iff.mp hp).2
  | add p q ih ih' | sub p q ih ih' | mul p q ih ih' =>
    exact max_le (ih (max_le_iff.mp hp).1) (ih' (max_le_iff.mp hp).2)

theorem nodes_replace (p : PolynomialTree m) (hc : 1 ≤ c) (h : ∀ i, (g i).nodes ≤ c) :
    (replace g p).nodes ≤ c*p.nodes := by
  induction p with
  | const => simpa only [replace,PolynomialTree.nodes,mul_one] using hc
  | var i => simpa only [replace,PolynomialTree.nodes,mul_one] using h i
  | neg p ih | pow p _ ih =>
    simp only [replace,PolynomialTree.nodes,mul_add,mul_one]
    omega
  | add p q ih ih' | sub p q ih ih' | mul p q ih ih' =>
    simp only [replace,PolynomialTree.nodes,mul_add,mul_one]
    omega

end Tree

end SharpPeriods.Slots
