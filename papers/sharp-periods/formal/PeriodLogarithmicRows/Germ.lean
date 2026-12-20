module

public import PeriodLogarithmicRows.Holomorphic

@[expose] public section

/-!
# The logarithmic rows form a basis of the normalized Deligne lattice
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
open RelativeBetti.DiscMonodromy (Germ)

structure Lattice (g : Germ C.ring) where
  X : Sq K C.r
  invertible : IsUnit X
  rep : Matches X (fun z => A.matrix D C e (g.point z))
  normal : BoundaryPull.Nil (BoundaryLattice.pull C.t (C.matrix D.F) g.germ) (BoundaryLattice.domain X⁻¹)

theorem dressed {r : ℕ} {U : Sq K r} (h : IsUnit U) {B : Sq O r} (k : IsUnit B) :
    BoundaryLattice.domain (B.map inc*U⁻¹)⁻¹=BoundaryLattice.domain U := by
  have t : (B.map inc*U⁻¹)⁻¹=U*B⁻¹.map inc := by
    apply Matrix.inv_eq_right_inv
    rw [mul_assoc,← mul_assoc U⁻¹,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
      one_mul,← Matrix.map_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp k)]
    exact map_one inc.mapMatrix
  rw [t]
  ext v
  change Matrix.vecMul v (U*B⁻¹.map inc)∈BoundaryLattice.standard r ↔ Matrix.vecMul v U∈BoundaryLattice.standard r
  rw [← Matrix.vecMul_vecMul]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨Matrix.vecMul z B,?_⟩
    rw [BoundaryLattice.embed_vec,hz,Matrix.vecMul_vecMul,← Matrix.map_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp k),
      show (1:Sq O r).map inc=1 from map_one inc.mapMatrix,Matrix.vecMul_one]
  rintro ⟨z,hz⟩
  exact ⟨Matrix.vecMul z B⁻¹,(BoundaryLattice.embed_vec _ _).trans (congrArg (fun v => Matrix.vecMul v _) hz)⟩
end Frame


end SharpPeriods.LogarithmicRows
