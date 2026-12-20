module

public import PeriodLogarithmicRows.Deck

@[expose] public section

/-!
# An explicit holomorphic change of frame on the canonical extension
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
open BoundaryTransport (Tube)
variable {c : ℝ} (G : Tube C.ring c) (Y : Disc.LogSolution (G.matrix C.t (C.matrix D.F)) c)
open BoundaryLattice (Sq)
variable (e : Slots C.r m n)
open RelativeBetti.Monodromy (translate periodic)
open Exponential (turn)
variable (p : MarkedDisc.Parts (A.values D C G.toGerm)) {V : Sq ℂ C.r}
  (h : ∀ w : Half c,A.observed D C G Y e w=step e (p.log w.val)*V)
open scoped Matrix.Norms.Operator

theorem power {r : ℕ} (B : Sq ℂ r) (g : B^2=0) (w : ℂ) :
    BoundaryDisc.power B w=1+w • B := by
  have t : (w • B)^2=0 := by rw [smul_pow,g,smul_zero]
  rw [BoundaryDisc.power,BoundaryDisc.finite_exp _ t,IsNilpotent.exp_eq_sum t]
  simp [Finset.sum_range_succ]

include h
theorem evolution (u : IsUnit V) (w : ℂ) :
    V * BoundaryDisc.power (BoundaryDisc.residue 2 Y.M) w=step e (w • p.order)*V := by
  rw [power _ (BoundaryDisc.nil (square A D C G Y e p h u)),step,scaled,mul_add,add_mul,
    mul_one,one_mul,mul_smul_comm,smul_mul_assoc,residue A D C G Y e p h u]

theorem extend (u : IsUnit V) {z : ℂ} (hz : z∈BoundaryDisc.puncture c) :
    A.matrix D C e (G.point z) * BoundaryDisc.frame Y (BoundaryDisc.residue 2 Y.M) z=
      step e (p.regular z)*V := by
  let w : Half c := ⟨Complex.log z,BoundaryDisc.real_log hz⟩
  have x : Complex.exp w.val=z := Complex.exp_log hz.1
  have t := h w
  rw [observed,x] at t
  rw [BoundaryDisc.frame,BoundaryDisc.untwist,← mul_assoc,t,mul_assoc,evolution A D C G Y e p h u,
    ← mul_assoc,← step_add]
  have v : p.log w.val+(-Complex.log z) • p.order=p.regular z := by
    rw [MarkedDisc.Parts.log,x,neg_smul]
    change Complex.log z • p.order+p.regular z+ -(Complex.log z • p.order)=_
    abel
  rw [v]
end Frame


end SharpPeriods.LogarithmicRows
