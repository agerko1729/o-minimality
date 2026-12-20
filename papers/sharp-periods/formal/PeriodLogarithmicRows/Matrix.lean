module

public import PeriodLogarithmicRows.Constant
public import PeriodLogarithmicRows.Triangular

@[expose] public section

/-!
# Comparison with a fundamental matrix in an arbitrary algebraic chart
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

def slots (q : RationalEtale.Pt C.ring) : Slots C.r m n :=
  (MixedFlags.basis D C (Op.mem C.U q)).indexEquiv (A.b (Op.point C.U q))

def matrix (q : RationalEtale.Pt C.ring) : Sq ℂ C.r := fun i j => RegularSections.row D C (A.v (e i)) j q

theorem invertible (q : RationalEtale.Pt C.ring) : IsUnit (A.matrix D C e q) := by
  let b := ((A.b (Op.point C.U q)).reindex e.symm).map (BoundaryMixed.read D C q)
  have h : (A.matrix D C e q).row=b := by
    funext i
    rw [show b=((A.b _).reindex e.symm).map (BoundaryMixed.read D C q) from rfl,Module.Basis.map_apply,
      Module.Basis.reindex_apply,Equiv.symm_symm]
    rfl
  exact Matrix.linearIndependent_row_iff_isUnit.mp (h.symm ▸ b.linearIndependent)

def observed (w : Half c) := A.matrix D C e (G.point (Complex.exp w.val))*Y.Y w.val

theorem read (i : Fin m ⊕ Fin n) (j : Fin C.r) (w : Half c) :
    A.observed D C G Y e w (e.symm i) j=pairing D C G Y (A.v i) (Pi.single j 1) w := by
  rw [observed,Matrix.mul_apply,solution]
  simp only [matrix,Equiv.apply_symm_apply]

variable (p : MarkedDisc.Parts (A.values D C G.toGerm))

def correctedMatrix (w : Half c) := step e (-p.log w.val) * A.observed D C G Y e w

theorem corrected_eq (h : p.Valid c) (w z : Half c) :
    A.correctedMatrix D C G Y e p w=A.correctedMatrix D C G Y e p z := by
  ext i j
  obtain ⟨k,rfl⟩ := e.symm.surjective i
  simp only [correctedMatrix,action,read]
  cases k with
  | inl k => simpa using A.fixed D C G Y (Pi.single j 1) k w z
  | inr k =>
    simp only [Sum.elim_inr,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
    exact A.constant D C G Y p _ h k w z

theorem observed_eq (h : p.Valid c) : ∃ V : Sq ℂ C.r,IsUnit V ∧
    ∀ w : Half c,A.observed D C G Y e w=step e (p.log w.val)*V := by
  let z : Half c := ⟨(↑(c-1):ℂ),sub_one_lt c⟩
  have q := (unit e (-p.log z.val)).mul
    ((A.invertible D C e (G.point (Complex.exp z.val))).mul (Y.unit _ z.2))
  refine ⟨A.correctedMatrix D C G Y e p z,q,fun w => ?_⟩
  rw [← corrected_eq A D C G Y e p h w,correctedMatrix,← mul_assoc,← step_add,add_neg_cancel,step_zero,one_mul]
end Frame


end SharpPeriods.LogarithmicRows
