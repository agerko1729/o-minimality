module

public import PeriodGeometricGlobal.Image
public import PeriodCurveTest.Equivalence

@[expose] public section

/-!
# Adapting an arbitrary algebraic punctured disc to a differential chart, including at infinity
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open CategoryTheory AlgebraicGeometry AlgebraicBundle Set Filter Function
open scoped Schemes Topology

theorem joint {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {p q : ℂ → (R →ₐ[ℂ] ℂ)}
    (h : ∀ r, (fun z => p z r) =ᶠ[𝓝[≠] (0:ℂ)] (fun z => q z r)) :
    p =ᶠ[𝓝[≠] (0:ℂ)] q := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := R)
  filter_upwards [eventually_all.mpr (fun i : s => h i.val)] with z hz
  exact AlgHom.ext_of_adjoin_eq_top hs (fun x hx => hz ⟨x,hx⟩)

variable {S : Schemes.Space} [Smooth S.hom]
  (M : S.left.Modules) [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (U : Op S) {c : ℝ} (A : CurveTest.Arc (Op.ring U) c)

def point (z : ℂ) := Op.point U (A.point z)

theorem chart : ∃ C : Chart M, ∃ b : ℝ, ∃ B : CurveTest.Arc C.ring b,
    point U A =ᶠ[𝓝[≠] (0:ℂ)] point C.U B := by
  obtain ⟨H⟩ := A.place
  let p := FieldPoint.ofMap U H.f
  have hp : p.center ∈ U.val := FieldPoint.from_mem U H.f
  obtain ⟨C,hC,hi⟩ := shrink M U.val p.center hp
  have h : C.U ≤ U := hi
  let f := p.onRing C.U hC
  obtain ⟨b,B,hB⟩ := (H.V.arcs f).exists
  have ha : A.point =ᶠ[𝓝[≠] (0:ℂ)] (fun z => (B.point z).comp (Op.res U C.U h)) := by
    refine joint fun r => ?_
    have hr : f (Op.res U C.U h r) = H.f r :=
      (p.on_res U hp C.U h hC r).trans (DFunLike.congr_fun (FieldPoint.on_from U H.f) r)
    exact (A.germ_rep r).eq (hB (Op.res U C.U h r)) (by rw [hr,H.value])
  refine ⟨C,b,B,?_⟩
  filter_upwards [ha] with z hz
  exact (congrArg (Op.point U) hz).trans (Op.point_res U C.U h _)

theorem chart_near : ∃ C : Chart M, ∃ b : ℝ, ∃ B : CurveTest.Arc C.ring b, ∃ d ≤ min c b,
    ∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.exp d → point U A z = point C.U B z := by
  obtain ⟨C,b,B,he⟩ := chart M U A
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨C,b,B,min (Real.log δ) (min c b),min_le_right _ _,fun z hz ht => h ?_ hz⟩
  rw [dist_zero_right,← Real.exp_log hδ]
  exact ht.trans_le (Real.exp_le_exp.mpr (min_le_left _ _))

end SharpPeriods.RelativeBetti.Monodromy
