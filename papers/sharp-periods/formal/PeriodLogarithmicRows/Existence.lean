module

public import PeriodLogarithmicRows.Germ

@[expose] public section

/-!
# The canonical lattice on every meromorphic arc
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


open BoundaryLattice (Matches Sq)
open CurveTest.DiscGerm
open scoped CurveTest CurveTest.DiscGerm
namespace Frame
variable (A : Frame P m n)
variable (D : Image P) (C : Chart D.M)
open BoundaryTransport (Tube)
variable {c : ℝ} (G : Tube C.ring c) (Y : Disc.LogSolution (G.matrix C.t (C.matrix D.F)) c)
variable (e : Slots C.r m n)
variable (p : MarkedDisc.Parts (A.values D C G.toGerm))

theorem tube (hp : p.Valid c) (hY : BoundaryDisc.Controlled Y) : Nonempty (A.Lattice D C e G.toGerm) := by
  obtain ⟨V,hv,h⟩ := A.observed_eq D C G Y e p hp
  have ht := BoundaryDisc.selected (A.square D C G Y e p h hv)
  obtain ⟨Q,hQ⟩ := BoundaryLattice.chart (show BoundaryDisc.Canonical Y (BoundaryDisc.residue 2 Y.M)
    from ⟨ht,hY.meromorphic _ ht.2⟩)
  let B := LogarithmicRows.holomorphic e p V
  have b : IsUnit B := holomorphic_unit e p hv
  have t : Matches (B.map inc*Q.U⁻¹)
      (fun z => (step e (p.regular z)*V)*(BoundaryDisc.frame Y Q.B z)⁻¹) :=
    (holomorphic_rep e p V).mul (Q.rep.inv Q.unit)
  refine ⟨⟨B.map inc*Q.U⁻¹,(b.map inc.mapMatrix).mul (Matrix.isUnit_nonsing_inv_iff.mpr Q.unit),?_,?_⟩⟩
  · intro i j
    apply (t i j).congr
    filter_upwards [BoundaryDisc.near (c:=c)] with z hz
    rw [hQ,← A.extend D C G Y e p h hv hz,mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (BoundaryDisc.invertible Y _ hz)),mul_one]
  rw [dressed Q.unit b]
  exact Q.normal (BoundaryRegular.represents G.toGerm _ _)

open RelativeBetti.DiscMonodromy (Germ)
theorem lattice (g : Germ C.ring) (t : CurveTest.Test C.t (C.matrix D.F)) : Nonempty (A.Lattice D C e g) := by
  let a := A.parts D C g
  obtain ⟨q,hq,hv,⟨Y⟩⟩ := ((MarkedDisc.small g.analytic).and
    (a.valid.and (BoundaryRegular.solutions g C.t (C.matrix D.F)))).exists
  let b : Tube C.ring q := ⟨g,fun z hz hn => hq ⟨z,hz,hn⟩⟩
  exact A.tube D C b Y e a hv (BoundaryRegular.logarithmic g t Y).1
end Frame


end SharpPeriods.LogarithmicRows
