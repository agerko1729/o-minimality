module

public import PeriodLogarithmicLimit.Horizontal

@[expose] public section

/-!
# The limiting Betti graph is exactly Deligne specialization on every cover
-/

noncomputable section

namespace SharpPeriods.LogarithmicLimit

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}

open BoundaryTransport (Tube)
open BoundaryLattice (Sq)
open BoundaryDisc (puncture ramify)
variable (A : Frame P m n) {d : ℤ} (D : PerversePeriods.Realization P d) (C : Chart D.image.M)
  {c : ℝ} (G : Tube C.ring c) (Y : BoundaryMixed.Solution D C G.toGerm c) (e : LogarithmicRows.Slots C.r m n)
  (p : MarkedDisc.Parts (A.values D.image C G.toGerm))
  {V : Sq ℂ C.r} (v : IsUnit V)
  (h : ∀ w : RelativeBetti.Monodromy.left c,A.observed D.image C G Y e w=step e (p.log w.val)*V)
  {b : ℕ} {hb : 0<b} (Q : BoundaryLattice.Chart (ramify Y hb) {0})

open AlgebraicBundle.Arc (logCoord)
open RelativeBetti.Monodromy (punctured left)
variable {z : ℂ} (hz : 0<z.im)

include h
theorem central (i : Fin m ⊕ Fin n) :
    read D C G Y z ((step e (p.regular 0)*V).row (e.symm i))=
      shifted A (point D C G z) (MarkedDisc.limiting p (w hz c) 0) i := by
  let a := MarkedDisc.limiting p (w hz c) 0
  let X := A.observed D.image C G Y e (w hz c)
  have t : step e (p.regular 0)*V=step e (-a)*X := by
    rw [show X=_ from h _,← mul_assoc,← step_add]
    have k : -a + p.log (w hz c).val=p.regular 0 := by dsimp only [a,MarkedDisc.limiting];abel
    rw [k]
  rw [t]
  have ev (k) : read D C G Y z (X.row (e.symm k))=A.b (point D C G z) k :=
    evaluate A D C G Y e hz k
  cases i with
  | inl j =>
    have b : (step e (-a)*X).row (e.symm (.inl j))=X.row (e.symm (.inl j)) := by
      funext k
      simpa only [Matrix.row,Sum.elim_inl,add_zero] using action e (-a) X (.inl j) k
    rw [b,ev];rfl
  | inr i =>
    have b : (step e (-a)*X).row (e.symm (.inr i))=
        X.row (e.symm (.inr i)) - ∑ j,a i j • X.row (e.symm (.inl j)) := by
      funext k
      simpa only [Matrix.row,Sum.elim_inr,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,
        Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg] using action e (-a) X (.inr i) k
    rw [b,map_sub,map_sum]
    simp only [map_smul,ev]
    rfl

include v
theorem comparison (s : Set (Fin m ⊕ Fin n)) :
    (BoundaryMixed.limit D C G.toGerm Q (A.sub s)).map (read D C G Y z).toLinearMap=
      Submodule.span ℂ (shifted A (point D C G z) (MarkedDisc.limiting p (w hz c) 0) '' s) := by
  rw [limit A D C G Y e p v h Q,LogarithmicFlags.rows,Submodule.map_span,← image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨j,a,rfl⟩
    refine ⟨e j,a,?_⟩
    have k := (central A D C G Y e p h hz (e j)).symm
    rw [e.symm_apply_apply] at k
    exact k
  rintro ⟨j,a,rfl⟩
  exact ⟨e.symm j,by simpa,central A D C G Y e p h hz j⟩


end SharpPeriods.LogarithmicLimit
