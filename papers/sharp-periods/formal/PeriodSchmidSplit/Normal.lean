module

public import PeriodSchmidSplit.Trace

@[expose] public section

/-!
# Normality of the degree-zero component by the trace norm identity
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}


variable {H R T X Y : Mat r}
variable (h : H.PosDef) (b : Adjoint H T R) (a : Adjoint H X Y)
  (e : bracket T X=X+X) (d : bracket T R+bracket X Y=T+R+(T+R))
open Hodge.Adjoint
include h b a e d
/-- The two squared norms have opposite signs, so both vanish. -/
theorem normal : bracket T R=0 ∧ bracket R X=X+X := by
  let Z := bracket T R
  let P := bracket R X-(X+X)
  let Q := bracket Y T-(Y+Y)
  have t := b.flip h.isHermitian
  have u : Adjoint H Z Z := (b.mul t).sub (t.mul b)
  have v : Adjoint H P Q := ((t.mul a).sub (a.mul t)).sub (a.add a)
  have m : bracket T P-(P+P)=bracket Z X := by
    have i : bracket T P=bracket T (bracket R X)-(bracket T X+bracket T X) := by
      unfold P bracket
      noncomm_ring
    rw [i,jacobi,e]
    unfold P Z bracket
    noncomm_ring
  have g : (P * Q).trace=(Z * bracket X Y).trace := by
    calc
      _=(bracket Y T * P).trace-((Y+Y) * P).trace := by rw [trace_mul_comm,show Q=_ from rfl,sub_mul,trace_sub]
      _=(Y * (bracket T P-(P+P))).trace := by rw [cyclic,add_mul,mul_sub Y (bracket T P),mul_add Y P P,trace_sub]
      _=_ := by rw [m,trace_mul_comm,cyclic]
  have r : (Z * R).trace=0 := by rw [show Z=bracket T R from rfl,cyclic,bracket,sub_self,mul_zero,trace_zero]
  have s : (Z * T).trace=0 := by
    rw [show Z=bracket T R from rfl,trace_mul_comm,← cyclic,bracket,sub_self,zero_mul,trace_zero]
  have j : (Z * Z).trace+(P * Q).trace=0 := by
    rw [g,← trace_add,← mul_add,show Z+bracket X Y=_ from d]
    simp only [mul_add,trace_add,r,s,add_zero]
  have k := congrArg Complex.re j
  rw [Complex.add_re,Complex.zero_re] at k
  obtain ⟨m,n⟩ := (add_eq_zero_iff_of_nonneg (u.nonneg h) (v.nonneg h)).mp k
  exact ⟨definite u h m,sub_eq_zero.mp (definite v h n)⟩


end SharpPeriods.SchmidSplit
