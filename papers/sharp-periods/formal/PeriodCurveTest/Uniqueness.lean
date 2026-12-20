module

public import PeriodCurveTest.Fields
public import PeriodCurveTest.Derivatives

@[expose] public section

/-!
# Unique continuation of the logarithmic derivative to a separable curve field
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

variable {k H L : Type} [Field k] [Field H] [Field L] [Algebra k H]
  (g : H →+* L) (D : RingDerivative H) (E : RingDerivative L)

def agreement : Subfield H where
  carrier := {x | E.op (g x) = g (D.op x)}
  zero_mem' := by simp
  one_mem' := by simp [E.one,D.one]
  add_mem' hx hy := by simp only [Set.mem_ofPred_eq,map_add];rw [hx,hy]
  neg_mem' hx := by simp only [Set.mem_ofPred_eq,map_neg]; rw [hx]
  mul_mem' hx hy := by simp only [Set.mem_ofPred_eq,map_mul,E.product,D.product,map_add];rw [hx,hy]
  inv_mem' {x} hx := by
    by_cases he : x = 0
    · simp [he]
    have h : E.op (g (x*x⁻¹)) = g (D.op (x*x⁻¹)) := by rw [mul_inv_cancel₀ he,map_one,E.one,D.one,map_zero]
    simp only [map_mul,E.product,D.product,map_add] at h
    rw [hx] at h
    exact mul_left_cancel₀ ((map_ne_zero g).mpr he) (add_left_cancel h)

theorem unique_chain [Algebra.IsSeparable k H] (hc : ∀ c, algebraMap k H c ∈ agreement g D E) (x : H) :
    E.op (g x) = g (D.op x) := by
  let : Algebra k L := (g.comp (algebraMap k H)).toAlgebra
  let f : H →ₐ[k] L := { g with commutes' := fun _ => rfl }
  apply sub_eq_zero.mp
  refine vanishes f (E.op.comp g.toAddMonoidHom - g.toAddMonoidHom.comp D.op) ?_ ?_ x
  · intro a b
    change E.op (g (a*b)) - g (D.op (a*b)) = (E.op (g a) - g (D.op a))*g b + g a*(E.op (g b)-g (D.op b))
    simp only [map_mul,E.product,D.product,map_add]
    ring
  · exact fun y => sub_eq_zero.mpr (hc y)

theorem unique_curve [CharZero H] {t : H} (hf : Module.Finite (IntermediateField.adjoin k {t}) H)
    (hc : ∀ c, E.op (g (algebraMap k H c)) = g (D.op (algebraMap k H c)))
    (ht : E.op (g t) = g (D.op t)) (x : H) : E.op (g x) = g (D.op x) := by
  let U := (agreement g D E).toIntermediateField hc
  have h : IntermediateField.adjoin k {t} ≤ U := IntermediateField.adjoin_simple_le_iff.mpr ht
  have := hf
  exact unique_chain g D E (k := IntermediateField.adjoin k {t}) (fun c => h c.property) x

end SharpPeriods.CurveTest
