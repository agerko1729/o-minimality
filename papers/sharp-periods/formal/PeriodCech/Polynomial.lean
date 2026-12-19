module

public import PeriodGeometry.ChartSigns
public import SharpLN.OrdinarySigns
public import PeriodSphere.Complex

@[expose] public section

/-!
# Real coordinates of complex polynomials preserving degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes MvPolynomial
open SharpLN.Ordinary (coeffs coeffs_eval coeffs_degree)
open AlgebraicChart (PolyOnReal)
open Sphere (read write CSpace)

namespace ComplexPolynomial

variable {n : ℕ} (p : CPoly n)

theorem expanded : PolyOnReal (fun x : Sphere.Space n => eval (read x) p) p.totalDegree :=
  PolyOnReal.poly (fun i => PolyOnReal.pair (i.castAdd n) (SharpLN.Formula.rightIndex (Nat.le_add_left n n) i)) p

def component (l : ℂ →L[ℝ] ℝ) : RPoly (n+n) := coeffs l (expanded p).choose

theorem degree (l : ℂ →L[ℝ] ℝ) : (component p l).totalDegree ≤ p.totalDegree :=
  (coeffs_degree ..).trans (expanded p).choose_spec.1

theorem evaluates (l : ℂ →L[ℝ] ℝ) (x : Sphere.Space n) : eval x (component p l) = l (eval (read x) p) := by
  rw [component,coeffs_eval]
  exact congrArg l ((expanded p).choose_spec.2 x)

abbrev re := component p Complex.reCLM
abbrev im := component p Complex.imCLM

def sq := re p * re p + im p * im p

theorem sq_degree {d : ℕ} (h : p.totalDegree ≤ d) : (sq p).totalDegree ≤ d+d := by
  have hr := (degree p Complex.reCLM).trans h
  have hi := (degree p Complex.imCLM).trans h
  exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add hr hr))
    ((totalDegree_mul ..).trans (Nat.add_le_add hi hi)))

theorem sq_eval (x : Sphere.Space n) : eval x (sq p) = Complex.normSq (eval (read x) p) := by
  simp only [sq,re,im,map_add,map_mul,evaluates,Complex.normSq_apply]
  rfl

theorem sq_zero (x : Sphere.Space n) : eval x (sq p) = 0 ↔ eval (read x) p = 0 := by
  rw [sq_eval,Complex.normSq_eq_zero]

end ComplexPolynomial
end SharpPeriods.Cech
