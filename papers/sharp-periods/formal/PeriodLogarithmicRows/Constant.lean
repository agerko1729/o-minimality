module

public import PeriodLogarithmicRows.Reading

@[expose] public section

/-!
# The corrected period matrix is constant on the exponential cover
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


namespace Frame
variable (A : Frame P m n)
variable (D : Image P) (C : Chart D.M)
abbrev Half := RelativeBetti.Monodromy.left
open BoundaryTransport (Tube)
variable {c : ℝ} (G : Tube C.ring c) (Y : Disc.LogSolution (G.matrix C.t (C.matrix D.F)) c)
variable (p : MarkedDisc.Parts (A.values D C G.toGerm)) (v : Fin C.r → ℂ)

def correctedValue (i : Fin n) (w : Half c) :=
  pairing D C G Y (A.v (.inr i)) v w -
    ∑ j,p.log w.val i j * pairing D C G Y (A.v (.inl j)) v w

theorem expansion (l : Fin n → Fin m → Schemes.Point S → ℂ) (i : Fin n) (w : Half c) :
    A.correctedValue D C G Y p v i w=
      pairing D C G Y (A.flat l i) v w+
      ∑ j,(l i j (point D C G w)-p.log w.val i j)*pairing D C G Y (A.v (.inl j)) v w := by
  let ev : MixedComparison.V P (point D C G w) →ₗ[ℂ] ℂ :=
    (Module.Dual.eval ℂ _ (column D C G Y w v)).comp (D.identify.toDR _).toLinearMap
  have h : pairing D C G Y (A.flat l i) v w=pairing D C G Y (A.v (.inr i)) v w-
      ∑ j,l i j (point D C G w)*pairing D C G Y (A.v (.inl j)) v w := by
    change ev (A.flat l i _)=_
    simp only [flat,map_sub,map_sum,map_smul,smul_eq_mul]
    rfl
  rw [h,correctedValue]
  simp only [sub_mul,Finset.sum_sub_distrib]
  abel

theorem fixed (j : Fin m) (a b : Half c) :
    pairing D C G Y (A.v (.inl j)) v a=pairing D C G Y (A.v (.inl j)) v b :=
  ((IsLocallyConstant.iff_eventually_eq _).mpr (fun w =>
    LogarithmicRows.locally D C G Y _ v w (A.flat_left j _))).apply_eq_of_preconnectedSpace a b

theorem constant (h : p.Valid c) (i : Fin n) (a b : Half c) :
    A.correctedValue D C G Y p v i a=A.correctedValue D C G Y p v i b := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace ((IsLocallyConstant.iff_eventually_eq _).mpr ?_) a b
  intro w
  let l := A.logs (point D C G w)
  have hz := LogarithmicRows.locally D C G Y (A.flat l i) v w
    (A.locally C.U (G.point (Complex.exp w.val)) i)
  filter_upwards [hz,eventually_all.mpr (A.branches D C h w i)] with t ht hj
  rw [expansion A D C G Y p v l,expansion A D C G Y p v l,ht]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => congrArg₂ (·*·) (hj j) (fixed A D C G Y v j t w))
end Frame


end SharpPeriods.LogarithmicRows
