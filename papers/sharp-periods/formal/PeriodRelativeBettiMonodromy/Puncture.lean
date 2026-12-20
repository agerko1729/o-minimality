module

public import PeriodRelativeBettiMonodromy.Arc
public import PeriodRelativeBettiMonodromy.Jump

@[expose] public section

/-!
# Quasi-unipotence of every geometric meromorphic punctured-disc loop
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods Exponential
open scoped Topology Schemes

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) {c : ℝ}
  (f : C(punctured c,Schemes.Point S)) (h : Geometric f)

include h

theorem generator : ∃ (x : Schemes.Point S) (γ : Path x x) (u : left c),
    Lifted (f.comp (parameter c)) u (translate c u) γ ∧ Bound P γ := by
  let D := GeometricGlobal.image P 0
  obtain ⟨C,b,B,d,hc,hb,he⟩ := charted D h
  obtain ⟨Z⟩ := solution D C B
  let Y := Arc.transport C D.F B Z
  obtain ⟨z,hz,hl⟩ := low hb
  let a := straight z
  have ha := straight_upper hz
  let γ := project D Y a ha
  let r : C(unitInterval,left c) :=
    ⟨fun t => ⟨Arc.logCoord b (a t),(hl t).trans_le hc⟩,
      (continuous_const.add (continuous_const.mul a.continuous)).subtype_mk _⟩
  have hr : r 1 = translate c (r 0) := by
    apply Subtype.ext
    change Arc.logCoord b (a 1) = Arc.logCoord b (a 0) + turn
    rw [a.target,a.source,Arc.next]
  refine ⟨Y.p z,γ,r 0,⟨⟨r,rfl,hr⟩,fun t => ?_⟩,controlled D Y a ha
    (bounded D C B Z (GeometricGlobal.rational P 0))⟩
  have hh : ‖(parameter c (r t)).val‖ < Real.exp d := by
    change ‖Complex.exp (Arc.logCoord b (a t))‖ < _
    rw [Complex.norm_exp]
    exact Real.exp_lt_exp.mpr (hl t)
  exact (he _ hh).symm

/-- The loop can have any winding number and need not stay inside
the affine chart or the neighborhood used at the puncture. -/
theorem puncture {a : punctured c} (γ : Path a a) : Bound P (γ.map f.continuous) := by
  obtain ⟨x,δ,u,hu,hδ⟩ := generator P f h
  obtain ⟨v,w,hw⟩ := lift c γ
  have he := jump c (hw.source.symm.trans hw.target)
  obtain ⟨b,hb⟩ := hw
  exact winding P (f.comp (parameter c)) (translate c) (fun z => congrArg f (periodic c z))
    hu hδ ⟨b,fun i => congrArg f (hb i)⟩ he

omit h in
theorem arc (U : Op S) (A : CurveTest.Arc (Op.ring U) c)
    {a : punctured c} (γ : Path a a) : Bound P (γ.map (algebraic U A).continuous) :=
  puncture P (algebraic U A) (original U A) γ

end SharpPeriods.RelativeBetti.Monodromy
