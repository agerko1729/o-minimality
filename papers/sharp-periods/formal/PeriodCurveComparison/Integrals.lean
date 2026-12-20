module

public import PeriodCurveComparison.Transport
public import PeriodCurveComparison.Motion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# From uniform approximation to exact differences of primitives
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Ladder
open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s)
open Matrix MeasureTheory intervalIntegral
variable {r : ℕ} {A : ℂ → Mat r} (h : Hol A (line s))

def delta (G : Edge s → Vector r) : Data s r := fun i =>
  G (true,i,false) - G (true,i,true) - (G (false,i,false) - G (false,i,true))

def integrals (w : Vector r) (a : ℂ → ℂ) (e : Edge s) (k : Fin r) :=
  ∫ t in (0:ℝ)..1, a (path C e t)*coeff C h w e k t

theorem hitting (w : Vector r) {a : ℂ → ℂ} (ha : Regular s a) :
    delta (integrals C h w a) ∈ differences C A := by
  have hb : Rational s (fun z => a z • w) := fun i => ha.mul (Regular.const s (w i))
  choose y hy he using fun u => primitives C h hb u (base C u) (base_mem C u) 0
  have eq (u i) : y u (C.sample i) = integrals C h w a (u,i,false) - integrals C h w a (u,i,true) := by
    ext k
    simp only [Pi.sub_apply,integrals]
    rw [integrate C h ha w (u,i,false) k (hy u), integrate C h ha w (u,i,true) k (hy u)]
    simp [path,origin,speed,he,test_sample,add_comm]
  exact ⟨_,_,_,hb,hy true,hy false,fun i => by rw [eq,eq]; rfl⟩

def effect (w : Vector r) (a : C(Edge s × I,ℂ)) : Data s r :=
  delta fun e k => ∫ t in (0:ℝ)..1, a (e,projIcc 0 1 zero_le_one t)*coeff C h w e k t

theorem effect_eq (w : Vector r) {a : C(Edge s × I,ℂ)} {f : ℂ → ℂ}
    (he : ∀ i, a i = f (trace C i)) : effect C h w a = delta (integrals C h w f) := by
  unfold effect
  apply congrArg delta
  ext e k
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
  dsimp only
  rw [projIcc_of_mem _ ht',he]
  rfl

theorem delta_cont : Continuous (delta (s := s) (r := r)) := by unfold delta; fun_prop

theorem effect_cont (w : Vector r) : Continuous (effect C h w) := by
  apply delta_cont.comp
  apply continuous_pi; intro e
  apply continuous_pi; intro k
  apply continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_eval.comp (continuous_fst.prodMk
    (continuous_const.prodMk (continuous_projIcc.comp continuous_snd)))).mul
      ((coeff_diff C h w e k).continuous.comp continuous_snd)

theorem attained (w : Vector r) {a : C(Edge s × I,ℂ)} (ha : a ∈ Runge.algebra (trace C) s) :
    effect C h w a ∈ differences C A := by
  have hc := (differences C A).closed_of_finiteDimensional.preimage (effect_cont C h w)
  apply closure_minimal (s := (Runge.restrictions (trace C) s : Set _)) _ hc ha
  rintro g ⟨f,hf,he⟩
  change effect C h w g ∈ differences C A
  rw [effect_eq C h w he]
  exact hitting C h w hf

end Ladder

end SharpPeriods.CurveComparison
