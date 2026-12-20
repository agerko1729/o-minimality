module

public import PeriodBoundaryTransport
public import PeriodLogarithmicLimit.Specialization

@[expose] public section

/-!
# The logarithmic frame in the horizontal coordinates of the perverse comparison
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

def path : C(punctured c,Schemes.Point S) where
  toFun w := Op.point C.U (G.point w.val)
  continuous_toFun := by
    apply (Op.embedding C.U).continuous.comp
    apply (AffineRings.continuous_iff _).mpr
    intro a
    exact continuous_iff_continuousAt.mpr fun w =>
      (G.wide _ w.2.1 w.2.2 a).continuousAt.comp_of_eq continuous_subtype_val.continuousAt rfl

def w (c : ℝ) : left c := ⟨logCoord c z,Arc.left hz⟩
abbrev point (z : ℂ) := BoundaryTransport.base C G (logCoord c z)
abbrev read (z : ℂ) : (Fin C.r → ℂ) ≃ₗ[ℂ] MixedComparison.V P (point D C G z) := BoundaryTransport.H D C G Y z

theorem evaluate (i : Fin m ⊕ Fin n) :
    read D C G Y z ((A.observed D.image C G Y e (w hz c)).row (e.symm i))=A.b (point D C G z) i := by
  apply (read D C G Y z).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have k := BoundaryTransport.coordinate D.image C G Y hz (A.b (point D C G z) i)
  refine Eq.trans ?_ k.symm
  funext j
  change (∑ l,RegularSections.row D.image C (A.v (e (e.symm i))) l _ * Y.Y _ l j)=_
  rw [e.apply_symm_apply]
  rfl

def shifted (x : Schemes.Point S) (a : MarkedMotion.ArrayLog n m) : Fin m ⊕ Fin n → MixedComparison.V P x :=
  Sum.elim (fun k => A.b x (.inl k)) (fun i => A.b x (.inr i)-∑ k,a i k • A.b x (.inl k))


end SharpPeriods.LogarithmicLimit
