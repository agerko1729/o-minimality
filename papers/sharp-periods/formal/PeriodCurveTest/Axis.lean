module

public import PeriodCurveTest.Constants
public import PeriodCurveTest.Derivatives
public import PeriodPoint.Field
public import PeriodNearby.Axis

@[expose] public section

/-!
# An étale transverse axis is a curve over its field of constants
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open AlgebraicChart MvPolynomial Matrix

namespace Axis

variable {n a : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n)

def poly := D.mapRing.comp D.pol

theorem constants (z : ℂ) : poly D (C z) = D.embed z := rfl

theorem generate (U : Subfield D.Field) (hc : ∀ c, D.embed c ∈ U) (hx : ∀ j, poly D (X j) ∈ U)
    (z : D.Field) : z ∈ U := by
  have hp (p) : poly D p ∈ U := Arithmetic.eval_inside (poly D) U.toSubring hc hx p
  have hr (x : D.Ring) : D.mapRing x ∈ U := by
    obtain ⟨p,q,hq,he⟩ := x.property
    have hu := (HolomorphicGerm.den_unit D.germ_analytic ⟨q,hq⟩).map D.mapRing
    have hv : poly D p = poly D q * D.mapRing x := by
      change D.mapRing (D.pol p) = D.mapRing (D.pol q) * D.mapRing x
      rw [← map_mul,show D.pol p = D.pol q * x from Subtype.ext he]
    rw [show D.mapRing x = poly D p / poly D q from (eq_div_iff hu.ne_zero).mpr ((mul_comm ..).trans hv.symm)]
    exact U.div_mem (hp p) (hp q)
  obtain ⟨y,w,_,he⟩ := IsFractionRing.div_surjective D.Ring z
  rw [← he]
  exact U.div_mem (hr _) (hr _)

theorem essential {K : Type} [Field K] [Algebra K D.Field]
    (hc : ∀ c, ∃ k : K, algebraMap K D.Field k = D.embed c) : Algebra.EssFiniteType K D.Field := by
  classical
  let s := Finset.univ.image fun j => poly D (X j)
  let U := IntermediateField.adjoin K (s : Set D.Field)
  refine IntermediateField.fg_top_iff.mp ⟨s,top_unique fun z _ => generate D U.toSubfield ?_ ?_ z⟩
  · intro c
    obtain ⟨k,hk⟩ := hc c
    rw [← hk]; exact U.algebraMap_mem k
  · exact fun j => IntermediateField.subset_adjoin _ _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)

theorem cardinal : Cardinal.mk D.Field ≤ Cardinal.mk ℂ := by
  let : Algebra ℂ D.Field := D.embed.toAlgebra
  have : Algebra.EssFiniteType ℂ D.Field := essential D (fun z => ⟨z,rfl⟩)
  exact essential_cardinal (Cardinal.aleph0_le_mk ℂ)

theorem unit : IsUnit ((poly D).mapMatrix (Descent.jacobian A)).det := by
  rw [← RingHom.map_det]
  change IsUnit (D.mapRing (D.pol (Descent.jacobian A).det))
  apply IsUnit.map D.mapRing
  apply (HolomorphicGerm.local_unit D.germ_analytic _).mpr
  rw [D.pol_value,(eval D.center).map_det]
  exact ((isUnit_iff_isUnit_det _).mp (A.nonsingular _ D.inside.1)).ne_zero

theorem kills (δ : RingDerivative D.Field)
    (hc : ∀ c, δ.op (D.embed c) = 0) (hm : ∀ j, δ.op (D.mapRing (D.marked j)) = 0) (z : D.Field) :
    δ.op z = 0 := by
  let M := (poly D).mapMatrix (Descent.jacobian A)
  let v := fun i => δ.op (poly D (X i))
  have h : M *ᵥ v = 0 := by
    funext j
    change ∑ k, poly D (pderiv k (A.eqs j)) * δ.op (poly D (X k)) = 0
    rw [← δ.chain (poly D) hc]
    induction j using Fin.addCases with
    | left j => exact hm j
    | right j => rw [poly,RingHom.comp_apply,D.auxiliary_zero,map_zero,map_zero]
  have hv := congrArg (fun w => M⁻¹ *ᵥ w) h
  rw [mulVec_mulVec,nonsing_inv_mul _ (unit D),one_mulVec,mulVec_zero] at hv
  exact generate D (zeros δ) hc (fun j => congrFun hv j) z

def derivative : RingDerivative D.Field :=
  ⟨D.calculus.diff (D.order.symm i),D.calculus.product (D.order.symm i)⟩

abbrev ground := zeros (derivative D i)

theorem scalar_mem (c : ℂ) : D.embed c ∈ ground D i := by
  change D.calculus.diff _ (algebraMap _ _ (D.num c)) = 0
  rw [← D.calculus.base_eq D.regular_ring,show D.calculus.base _ _ _ = _ from D.δ_num _ c,map_zero]

def scalar : ℂ →+* ground D i := D.embed.codRestrict _ (scalar_mem D i)

theorem other {j : Fin n} (hj : D.order.symm i ≠ j) : D.mapRing (D.marked j) ∈ ground D i := by
  change D.calculus.diff _ (algebraMap _ _ (D.marked j)) = 0
  rw [← D.calculus.base_eq D.regular_ring,show D.calculus.base _ _ _ = _ from D.δ_marked _ j,ite_eq_right hj,map_zero]

/-- All the tangential coordinates are constants for the transverse
derivative. The Jacobian criterion leaves just one free parameter. -/
theorem finite : Module.Finite (IntermediateField.adjoin (ground D i) {D.parameter i}) D.Field := by
  let K := ground D i
  let L := IntermediateField.adjoin K {D.parameter i}
  have hc (c) : D.embed c ∈ L := L.algebraMap_mem (scalar D i c)
  have hm (j) : D.mapRing (D.marked j) ∈ L := by
    by_cases hj : D.order.symm i = j
    · subst j
      have hh : D.mapRing (D.marked (D.order.symm i)) =
          D.embed (A.u D.center (D.order.symm i)) + D.embed (D.ρ : ℂ) * D.parameter i := by
        rw [D.marked_rule,Equiv.apply_symm_apply]
        exact (D.mapRing.map_add _ _).trans (congrArg _ (D.mapRing.map_mul _ _))
      rw [hh]
      exact L.add_mem (hc _) (L.mul_mem (hc _) (IntermediateField.mem_adjoin_simple_self K _))
    · exact L.algebraMap_mem ⟨_,other D i hj⟩
  have : Algebra.EssFiniteType L D.Field := essential D (fun c => ⟨⟨_,hc c⟩,rfl⟩)
  have : Algebra.FormallyUnramified L D.Field := Point.unramified _ _ fun δ h =>
    kills D δ (fun c => h ⟨_,hc c⟩) (fun j => h ⟨_,hm j⟩)
  exact Algebra.FormallyUnramified.finite_of_free L D.Field

def trait (hi : i.val < D.s) : Trait (ground D i) (D.At i) D.Field where
  t := D.generator i
  prime := D.uniformizer i
  finite := by rw [← D.parameter_eq]; exact finite D i
  diff := derivative D i
  scalar c := c.property
  parameter := by rw [← D.parameter_eq];exact D.derivative_parameter i hi
  regular x := by
    obtain ⟨y,hy⟩ := D.axisDiff_transverse i hi x
    refine ⟨y,?_⟩
    rw [← hy]
    exact (D.calculus.base_eq (D.axis_regular i) _ _).symm

end Axis

end SharpPeriods.CurveTest
