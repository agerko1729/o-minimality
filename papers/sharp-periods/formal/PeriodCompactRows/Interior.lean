module

public import PeriodCompactRows.Motion

@[expose] public section

/-!
# Holomorphic Hodge columns in any realization of the geometric pair
-/

noncomputable section

namespace SharpPeriods.CompactRows

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


variable (B : Motion P X n) (D : Image P) (C : AlgebraicBundle.Chart D.M) (v : Sect P)

theorem decompose (p : Fin n → Point X → ℂ) (y : RationalEtale.Pt C.ring) (i : Fin C.r) :
    row D C v i y=row D C (B.adjust v p) i y+
      ∑ j,route B.b p (Op.point C.U y) j*row D C (B.column (Pi.single j 1)) i y := by
  let a := route B.b p (Op.point C.U y)
  let t := (BoundaryMixed.read D C y).toLinearMap.comp (B.shift (Op.point C.U y))
  have e : t a=∑ j,a j • t (Pi.single j 1) := by
    simp only [←map_smul,←Pi.single_smul,smul_eq_mul,mul_one,←map_sum,Finset.univ_sum_single]
  have b := congrFun e i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at b
  change _=BoundaryMixed.read D C y (v _-B.shift _ a) i+∑ j,a j * t (Pi.single j 1) i
  rw [map_sub,Pi.sub_apply,←b];exact (sub_add_cancel _ _).symm

set_option maxHeartbeats 800000 in
theorem interior [Smooth X.hom] (t : B.Follows v) (i : Fin C.r) :
    RationalSections.Holomorphic C.t (row D C v i) := by
  intro y
  obtain ⟨u⟩ := RationalMorphism.inverse C y
  obtain ⟨f,g,h⟩ := t
  obtain ⟨A,k,a⟩ := ProperPrimitives.interior f B.b g (Op.point C.U y)
  let z := RationalEtale.coords C.t y
  have c : RationalMorphism.track C u z=Op.point C.U y := congrArg (Op.point C.U) u.center
  have b (j : Fin n) : AnalyticAt ℂ (fun w => route B.b A.p (Op.point C.U (u.g w)) j) z :=
    analyticAt_pi_iff.mp (a _ z (RationalMorphism.probe C u) c) j
  have r := RegularSections.flat D C _ u (show B.adjust v A.p∈P.germs _ from ⟨_,k,h A⟩) i
  have s (j : Fin n) := RegularSections.flat D C (B.column (Pi.single j 1)) u ⟨_,univ_mem,B.flat _⟩ i
  refine ⟨u,(r.add (Finset.analyticAt_fun_sum Finset.univ (fun j _ => (b j).mul (s j)))).congr ?_⟩
  exact .of_forall fun w => (decompose B D C v A.p (u.g w) i).symm

end SharpPeriods.CompactRows
