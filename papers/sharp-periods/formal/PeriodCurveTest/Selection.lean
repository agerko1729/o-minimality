module

public import PeriodCurveTest.Remainder
public import PeriodAlteration.Implicit
public import PeriodGeometry.HolRing
public import PeriodPoint.Component

@[expose] public section

/-!
# Solving the generator equations in convergent complex germs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter SharpLN.LN AlgebraicChart Boxes MvPolynomial HolomorphicGerm

scoped instance : Algebra ℂ (Hol 1) := constant.toAlgebra

namespace Remainder

variable {n : ℕ} (D : Remainder ℂ (Fin n))
  (hd : ∀ i, eval D.center (D.den i) ≠ 0)

def value (x : Space n) : Space n := fun i => eval x (D.num i) / eval x (D.den i)

def implicitMap (p : Space 1 × Space n) := p.2 - D.center - p.1 0 • D.value p.2

include hd

theorem implicit_analytic : AnalyticAt ℂ D.implicitMap (0,D.center) := by
  have hy : AnalyticAt ℂ D.value D.center :=
    AnalyticAt.pi (fun i => (eval_analytic _ _).div (eval_analytic _ _) (hd i))
  have hu : AnalyticAt ℂ (fun p : Space 1 × Space n => p.1 0) (0,D.center) :=
    (Horizontal.proj_analytic _ _).comp analyticAt_fst
  exact (analyticAt_snd.sub analyticAt_const).sub (hu.fun_smul (hy.comp (f := Prod.snd) (x := (0,D.center)) analyticAt_snd))

theorem implicit_regular : Alteration.Nonsingular D.implicitMap (0,D.center) := by
  let g : Space n →L[ℂ] Space 1 × Space n := ContinuousLinearMap.inr ℂ _ _
  have he : (fun x => D.implicitMap (g x)) = (fun x => x - D.center) := by
    funext x
    change x - D.center - 0 • D.value x = x - D.center
    rw [zero_smul,sub_zero]
  intro v hv
  have ht := Alteration.D_comp (f := g) (D.implicit_analytic hd) (g.analyticAt D.center) v
  rw [he,Alteration.D_linear] at ht
  change _ = Alteration.D D.implicitMap (0,D.center) (0,v) at ht
  rw [hv] at ht
  change (fderiv ℂ (fun x => x - D.center) D.center) v = 0 at ht
  have hw : HasFDerivAt (fun x => x - D.center) (ContinuousLinearMap.id ℂ (Space n)) D.center :=
    (hasFDerivAt_id D.center).sub_const D.center
  rw [hw.fderiv] at ht
  exact ht

theorem selection : ∃ w : CPoly n →ₐ[ℂ] Hol 1, D.Solves w (coord 0) ∧
    ∀ p, origin (w p) = eval D.center p := by
  obtain ⟨f,hf,h0,he⟩ := Alteration.implicit (D.implicit_analytic hd)
    (by simp [implicitMap]) (D.implicit_regular hd)
  have hf' (i) : AnalyticAt ℂ (fun z => f z i) 0 := (Horizontal.proj_analytic i _).comp hf
  let w : CPoly n →ₐ[ℂ] Hol 1 := aeval (fun i => germ (hf' i))
  have ha (p : CPoly n) : AnalyticAt ℂ (fun z => eval (f z) p) 0 := (eval_analytic p _).comp hf
  have hw (p : CPoly n) : w p = germ (ha p) := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_eq,w.commutes]; simp only [algebraMap_eq,eval_C]; rfl
    | add p q hp hq => rw [map_add,hp,hq,← germ_add]; simp only [map_add]
    | mul_X p i hp => rw [map_mul,hp,show w (X i) = germ (hf' i) from aeval_X ..,← germ_mul]
                      simp only [map_mul,eval_X]
  have ho (p) : origin (w p) = eval D.center p := by rw [hw,origin_germ,h0]
  refine ⟨w,⟨fun i => (unit_iff _).mpr (by rw [ho]; exact hd i),fun i => ?_⟩,ho⟩
  rw [hw (D.num i),hw (D.den i),show w (X i) = germ (hf' i) from aeval_X ..]
  have hp : AnalyticAt ℂ (fun _ : Space 1 => D.center i) 0 := analyticAt_const
  change germ (((hf' i).sub hp).mul (ha (D.den i))) =
    germ ((Horizontal.proj_analytic 0 0).mul (ha (D.num i)))
  apply (germ_eq _ _).mpr
  have hn : eval (f 0) (D.den i) ≠ 0 := by rw [h0]; exact hd i
  filter_upwards [he,(ha (D.den i)).continuousAt.eventually_ne hn] with z hz hn'
  have ht : f z i - D.center i - z 0 * (eval (f z) (D.num i) / eval (f z) (D.den i)) = 0 := congrFun hz i
  change (f z i - D.center i) * _ = z 0 * eval (f z) (D.num i)
  rw [sub_eq_zero.mp ht,mul_assoc,div_mul_cancel₀ _ hn']

end Remainder

end SharpPeriods.CurveTest
