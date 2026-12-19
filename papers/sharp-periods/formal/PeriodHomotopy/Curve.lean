module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Integrating finite sums in an arbitrary complex vector space

A finite sum of continuous scalar functions times
fixed vectors has a weak integral. Testing against
the algebraic dual avoids assigning a topology
to a module of differential forms.
-/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped Classical

namespace SharpPeriods.Homotopy

variable {V W Y : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem separate {x y : V} (h : ∀ L : V →ₗ[ℂ] ℂ, L x = L y) : x = y :=
  (Module.Free.chooseBasis ℂ V).ext_elem (fun i => h ((Module.Free.chooseBasis ℂ V).coord i))

inductive Track : (ℝ → V) → Prop
  | term (a : ℝ → ℂ) (b : V) : Continuous a → Track (fun t => a t • b)
  | add {f g : ℝ → V} : Track f → Track g → Track (fun t => f t + g t)

def Moment (f : ℝ → V) (x : V) := ∀ L : V →ₗ[ℂ] ℂ, L x = ∫ t in (0:ℝ)..1, L (f t)

variable {f g : ℝ → V} {u : ℝ → W} {x y : V}

theorem Moment.unique (hx : Moment f x) (hy : Moment f y) : x = y := separate (fun L => (hx L).trans (hy L).symm)

theorem Moment.map (hx : Moment f x) (L : V →ₗ[ℂ] W) : Moment (fun t => L (f t)) (L x) :=
  fun q => hx (q.comp L)

theorem Moment.zero : Moment (fun _ => (0:V)) 0 := by intro L; simp

theorem Moment.mem (h : Moment f x) (S : Submodule ℂ V) (hf : ∀ t, f t ∈ S) : x ∈ S := by
  have he : (fun t => S.mkQ (f t)) = fun _ => 0 := funext fun t => (Submodule.Quotient.mk_eq_zero S).mpr (hf t)
  have hu := h.map S.mkQ
  rw [he] at hu
  exact (Submodule.Quotient.mk_eq_zero S).mp (hu.unique Moment.zero)

namespace Track

theorem const (x : V) : Track (fun _ => x) := by
  simpa only [one_smul] using term (fun _ => 1) x continuous_const

theorem map (h : Track f) (L : V →ₗ[ℂ] W) : Track (fun t => L (f t)) := by
  induction h with
  | term a b ha => simpa only [map_smul] using term a (L b) ha
  | add _ _ hf hg => simpa only [map_add] using hf.add hg

theorem neg (h : Track f) : Track (fun t => -f t) := h.map (-LinearMap.id)

theorem sub (h : Track f) (hg : Track g) : Track (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

theorem bilinear (h : Track f) (hu : Track u) (L : V →ₗ[ℂ] W →ₗ[ℂ] Y) : Track (fun t => L (f t) (u t)) := by
  induction h with
  | add _ _ hp hq => simpa only [map_add,LinearMap.add_apply] using hp.add hq
  | term a b ha =>
    induction hu with
    | add _ _ hp hq => simpa only [map_add] using hp.add hq
    | term c d hc =>
      simpa only [map_smul,LinearMap.smul_apply,smul_smul,Pi.mul_apply] using term (c*a) (L b d) (hc.mul ha)

theorem continuous (h : Track f) (L : V →ₗ[ℂ] ℂ) : Continuous (fun t => L (f t)) := by
  induction h with
  | term a b ha =>
    simp only [map_smul,smul_eq_mul]
    exact ha.mul continuous_const
  | add _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg

theorem sum_moments (hf : Track f) (hg : Track g) (hx : Moment f x) (hy : Moment g y) :
    Moment (fun t => f t + g t) (x+y) := by
  intro L
  simp only [map_add,hx L,hy L]
  exact (intervalIntegral.integral_add ((hf.continuous L).intervalIntegrable _ _) ((hg.continuous L).intervalIntegrable _ _)).symm

theorem existence (h : Track f) : ∃ x, Moment f x := by
  induction h with
  | term a b ha =>
    refine ⟨(∫ t in (0:ℝ)..1, a t) • b,fun L => ?_⟩
    simp only [map_smul,smul_eq_mul,intervalIntegral.integral_mul_const]
  | add hf hg hp hq =>
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hq
    exact ⟨x+y,hf.sum_moments hg hx hy⟩

def integral (h : Track f) : V := h.existence.choose

theorem moment (h : Track f) : Moment f h.integral := h.existence.choose_spec

end Track
end SharpPeriods.Homotopy

end

/-!
## Differentiating finite sums

The product rule holds for arbitrary complex
bilinear maps. Integration recovers the
difference of the endpoint values.
-/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped Classical

namespace SharpPeriods.Homotopy

variable {V W Y : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

inductive Curve : (ℝ → V) → (ℝ → V) → Prop
  | term (a d : ℝ → ℂ) (b : V) : (∀ t, HasDerivAt a (d t) t) → Continuous d →
      Curve (fun t => a t • b) (fun t => d t • b)
  | add {f g u v : ℝ → V} : Curve f u → Curve g v → Curve (fun t => f t + g t) (fun t => u t + v t)

namespace Curve

variable {f g u v : ℝ → V}

theorem track (h : Curve f u) : Track f := by
  induction h with
  | term a _ b ha _ => exact .term a b (continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt)
  | add _ _ hp hq => exact hp.add hq

theorem rate (h : Curve f u) : Track u := by
  induction h with
  | term _ d b _ hd => exact .term d b hd
  | add _ _ hp hq => exact hp.add hq

theorem const (x : V) : Curve (fun _ => x) (fun _ => 0) := by
  simpa only [one_smul,zero_smul] using term (fun _ => 1) (fun _ => 0) x (fun t => hasDerivAt_const t _) continuous_const

theorem line (x : V) : Curve (fun t => (t:ℂ) • x) (fun _ => x) := by
  simpa only [one_smul] using term (fun t => (t:ℂ)) (fun _ => 1) x
    (fun _ => Complex.ofRealCLM.hasDerivAt) continuous_const

theorem map (h : Curve f u) (L : V →ₗ[ℂ] W) : Curve (fun t => L (f t)) (fun t => L (u t)) := by
  induction h with
  | term a d b ha hd => simpa only [map_smul] using term a d (L b) ha hd
  | add _ _ hp hq => simpa only [map_add] using hp.add hq

theorem bilinear {p q : ℝ → W} (h : Curve f u) (hp : Curve p q) (L : V →ₗ[ℂ] W →ₗ[ℂ] Y) :
    Curve (fun t => L (f t) (p t)) (fun t => L (u t) (p t) + L (f t) (q t)) := by
  induction h with
  | add _ _ hs ht =>
    simp only [map_add,LinearMap.add_apply]
    convert hs.add ht using 1
    funext t
    exact add_add_add_comm _ _ _ _
  | term a d b ha hd =>
    induction hp with
    | add _ _ hs ht =>
      simp only [map_add]
      convert hs.add ht using 1
      funext t
      exact add_add_add_comm _ _ _ _
    | term c e y hc he =>
      have h₁ := continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt)
      have h₂ := continuous_iff_continuousAt.mpr (fun t => (hc t).continuousAt)
      have hu := term (fun t => a t * c t) (fun t => d t * c t + a t * e t) (L b y)
        (fun t => (ha t).fun_mul (hc t)) ((hd.mul h₂).add (h₁.mul he))
      simpa only [map_smul,LinearMap.smul_apply,smul_smul,add_smul,mul_comm] using hu

theorem derivative (h : Curve f u) (L : V →ₗ[ℂ] ℂ) (t : ℝ) : HasDerivAt (fun t => L (f t)) (L (u t)) t := by
  induction h with
  | term _ _ b ha _ =>
    simp only [map_smul,smul_eq_mul]
    exact (ha t).mul_const _
  | add _ _ hp hq =>
    simp only [map_add]
    exact hp.add hq

theorem unique (h : Curve f u) (hg : Curve f v) : u = v :=
  funext fun t => separate (fun L => (h.derivative L t).unique (hg.derivative L t))

theorem endpoints (h : Curve f u) : Moment u (f 1 - f 0) := by
  intro L
  rw [map_sub]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h.derivative L t) ((h.rate.continuous L).intervalIntegrable _ _)).symm

end Curve
end SharpPeriods.Homotopy