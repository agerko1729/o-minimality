module

public import PeriodRelativeBettiDisc.Approximate
public import PeriodRelativeBettiDisc.Homotopy

@[expose] public section

/-!
# Quasi-unipotence for arbitrary meromorphic germs on the stratum
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods Monodromy
open scoped Classical Topology Schemes AffineRings CurveTest.DiscGerm
open CurveTest

variable {S : Schemes.Space} {c : ℝ}
  (f : C(punctured c,Schemes.Point S)) (U : Op S) (A : Germ (Op.ring U))

def Near := ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ h : z ∈ punctured c, f ⟨z,h⟩ = Op.point U (A.point z)

def Meromorphic := ∃ (V : Op S) (B : Germ (Op.ring V)), Near f V B

variable [Smooth S.hom]

theorem adapt (h : Near f U A) :
    ∃ (V : Op S) (B : Germ (Op.ring V)), Algebra.IsStandardSmooth ℂ (Op.ring V) ∧ Near f V B := by
  let p := FieldPoint.ofMap U A.germ
  have hp : p.center ∈ U.val := FieldPoint.from_mem U A.germ
  obtain ⟨V,hV,hU,hS⟩ := Op.standard U.val p.center hp
  obtain ⟨B,hB⟩ := models (p.onRing V hV)
  have he : A.point =ᶠ[𝓝[≠] (0:ℂ)] (fun z => (B.point z).comp (Op.res U V hU)) := by
    refine joint fun r => ?_
    have hh : B.germ (Op.res U V hU r) = A.germ r := by
      rw [hB,p.on_res U hp]
      exact DFunLike.congr_fun (FieldPoint.on_from U A.germ) r
    exact (A.germ_rep r).eq (B.germ_rep _) hh.symm
  refine ⟨V,B,hS,?_⟩
  filter_upwards [h,he] with z hz ht h'
  rw [hz h',ht,Op.point_res]

variable (P : Pair S)

theorem exists_generator (h : Meromorphic f) : Generator P f := by
  obtain ⟨U,A,hA⟩ := h
  obtain ⟨V,B,hS,hB⟩ := adapt f U A hA
  have := hS
  obtain ⟨e,he,h₁,D,w,h₂⟩ := ((eventually_le_atBot c).and ((CurveTest.small hB).and (standard B))).exists
  apply larger P he f
  let y : C(Op.ring V →ₐ[ℂ] ℂ,Schemes.Point S) := ⟨Op.point V,(Op.embedding V).continuous⟩
  apply invariant P _ (y.comp w) _ _ (generator P (Monodromy.algebraic V D) (original V D))
  · intro z
    exact (congrArg y (h₂ z).1).trans (h₁ z.val z.property.1 z.property.2 (widen he z).property).symm
  exact fun z => congrArg y (h₂ z).2

theorem puncture (h : Meromorphic f) {a : punctured c} (γ : Path a a) :
    Conclusion P (γ.map f.continuous) := propagate P f (exists_generator f P h) γ

end SharpPeriods.RelativeBetti.DiscMonodromy
