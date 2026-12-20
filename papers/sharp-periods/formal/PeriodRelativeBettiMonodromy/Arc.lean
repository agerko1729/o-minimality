module

public import PeriodRelativeBettiMonodromy.Disc
public import PeriodRelativeBettiMonodromy.Shrink
public import PeriodHodge.Fundamental

@[expose] public section

/-!
# Algebraic germs and existence of fundamental solutions throughout a punctured disc
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods Exponential
open scoped Topology Schemes AffineRings

variable {S : Schemes.Space} [Smooth S.hom] {c : ℝ} (U : Op S) (A : CurveTest.Arc (Op.ring U) c)

def algebraic : C(punctured c,Schemes.Point S) :=
  ⟨fun z => point U A z,(Op.embedding U).continuous.comp ((AffineRings.continuous_iff (fun z : punctured c => A.point z)).mpr fun a =>
    continuous_iff_continuousAt.mpr fun z => (A.analytic a z.val z.property.1 z.property.2).continuousAt.comp
      continuous_subtype_val.continuousAt)⟩

/-- A continuous punctured-disc map need only be algebraic as a
meromorphic germ in some affine open of the base. -/
def Geometric (f : C(punctured c,Schemes.Point S)) : Prop :=
  ∃ (U : Op S) (b : ℝ) (A : CurveTest.Arc (Op.ring U) b) (d : ℝ),
    ∀ z : punctured c, ‖z.val‖ < Real.exp d → f z = point U A z.val

omit [Smooth S.hom] in
theorem original : Geometric (algebraic U A) := ⟨U,c,A,c,fun _ _ => rfl⟩

variable {P : Pair S} (D : GeometricPeriods.Image P) {f : C(punctured c,Schemes.Point S)}

theorem charted (h : Geometric f) : ∃ (C : Chart D.M) (b : ℝ) (B : CurveTest.Arc C.ring b) (d : ℝ),
    d ≤ c ∧ d ≤ b ∧ ∀ z : punctured c, ‖z.val‖ < Real.exp d → f z = point C.U B z.val := by
  obtain ⟨V,e,A,v,he⟩ := h
  obtain ⟨C,b,B,d,hd,hB⟩ := chart_near D.M V A
  refine ⟨C,b,B,min c (min d v),min_le_left _ _,(min_le_right _ _).trans
    ((min_le_left _ _).trans (hd.trans (min_le_right _ _))),fun z hz => ?_⟩
  have hu : ‖z.val‖ < Real.exp (min d v) := hz.trans_le (Real.exp_le_exp.mpr (min_le_right _ _))
  exact (he z (hu.trans_le (Real.exp_le_exp.mpr (min_le_right _ _)))).trans
    (hB z.val z.property.1 (hu.trans_le (Real.exp_le_exp.mpr (min_le_left _ _))))

theorem solution (C : Chart D.M) (B : CurveTest.Arc C.ring c) :
    Nonempty (Disc.LogSolution (B.matrix C.t (C.matrix D.F)) c) := by
  apply Disc.solution_on
  intro z hz he i j
  refine Finset.analyticAt_fun_sum _ fun t _ => ?_
  exact (analyticAt_id.mul (B.analytic (C.t t) z hz he).deriv).mul (B.analytic _ z hz he)

theorem low {b d : ℝ} (hd : d ≤ b) : ∃ z : ℂ, 0 < z.im ∧
    ∀ t, (Arc.logCoord b (straight z t)).re < d := by
  let u := b - d + 1
  have hu : 0 < u := by dsimp [u]; linarith
  refine ⟨(u:ℂ)*Complex.I,by simpa using hu,fun t => ?_⟩
  have h : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hk : b - 2*Real.pi*u < d := by
    have := mul_le_mul_of_nonneg_right h hu.le
    dsimp [u] at *
    linarith
  change (Arc.logCoord b ((u:ℂ)*Complex.I+(t.val:ℂ))).re < d
  simpa [Arc.logCoord,turn,Complex.mul_re,Complex.mul_im,sub_eq_add_neg] using hk

end SharpPeriods.RelativeBetti.Monodromy
