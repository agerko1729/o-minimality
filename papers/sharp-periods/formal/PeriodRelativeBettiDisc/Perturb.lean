module

public import PeriodRelativeBettiDisc.Poles
public import PeriodRelativeBettiDisc.Solve
public import PeriodAlgebraicBundle.Implicit

@[expose] public section

/-!
# Solving perturbed square polynomial systems along a meromorphic germ
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function Variation.SmoothBase AlgebraicChart Matrix ApparentMeromorphic
open scoped Topology

variable {m : ℕ} (p : Fin m → Poly m) (a : ℂ → Vec m)

def MerVec (f : ℂ → Vec m) := ∀ i, MeromorphicAt (fun z => f z i) 0

theorem MerVec.eval {a : ℂ → Vec m} (h : MerVec a) (q : Poly m) : MeromorphicAt (fun z => MvPolynomial.eval (a z) q) 0 := by
  induction q using MvPolynomial.induction_on with
  | C x => simpa only [MvPolynomial.eval_C] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => x) 0).meromorphicAt
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval_mul,MvPolynomial.eval_X] using hp.fun_mul (h i)

def inverse (z : ℂ) := (matrix p (a z))⁻¹

theorem mer_inverse (h : MerVec a) : Mer (inverse p a) :=
  Mer.inv (fun i j => h.eval (jacobian p i j))

theorem linear (x y : Vec m) (i : Fin m) :
    rate x y (p i) = (matrix p x *ᵥ y) i := by
  rw [← evaluate_derivative]
  have h := (ContinuousLinearMap.proj i : Vec m →L[ℂ] ℂ).hasFDerivAt.comp x
    (AnalyticAt.pi (fun j => poly_analytic (p j) x)).differentiableAt.hasFDerivAt
  exact congrArg (fun D : Vec m →L[ℂ] ℂ => D y) h.fderiv

def step (k : ℕ) (z : ℂ) (u : Vec m) := a z + z^k • (inverse p a z *ᵥ u)

abbrev Triple (m : ℕ) := ℂ × (Vec m × ℂ)

theorem remainder (h : MerVec a) : ∃ r : Triple m → Vec m, (∀ i, Pole (fun x => r x i)) ∧
    ∀ (z w : ℂ) (v : Vec m), IsUnit (matrix p (a z)) →
      AlgebraicChart.evaluate p (a z + w • (inverse p a z *ᵥ v)) =
        AlgebraicChart.evaluate p (a z) + w • v + w^2 • r (z,v,w) := by
  let b : Triple m → Vec m := fun t => inverse p a t.1 *ᵥ t.2.1
  have hb (i) : Pole (fun t => b t i) := by
    refine Pole.sum Finset.univ (p := fun j (t : Triple m) => inverse p a t.1 i j * t.2.1 j) ?_
    intro j _
    have he : AnalyticAt ℂ (fun t : Triple m => t.2.1 j) 0 :=
      (Horizontal.proj_analytic _ _).comp (analyticAt_fst.comp analyticAt_snd)
    exact (Pole.meromorphic (mer_inverse p a h i j)).mul (.of he)
  choose r hr he using fun i => taylor (a := fun t : Triple m => a t.1) (b := b)
    (u := fun t => t.2.2) (fun i => Pole.meromorphic (h i)) hb (.of (analyticAt_snd.comp analyticAt_snd)) (p i)
  refine ⟨fun t i => r i t,hr,fun z w v hi => ?_⟩
  have hd : matrix p (a z) *ᵥ (inverse p a z *ᵥ v) = v := by
    rw [mulVec_mulVec,inverse,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hi),one_mulVec]
  funext i
  have e := he i (z,v,w)
  dsimp only [b] at e
  rwa [linear,hd] at e

theorem perturb (h : MerVec a) (hi : ∀ᶠ z in 𝓝[≠] (0:ℂ), IsUnit (matrix p (a z))) :
    ∃ (k : ℕ) (u : ℂ × Vec m → Vec m), AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), u (z,0) = 0) ∧ ∀ᶠ t in 𝓝 (0:ℂ × Vec m), t.1 ≠ 0 →
        AlgebraicChart.evaluate p (step p a k t.1 (u t)) = AlgebraicChart.evaluate p (a t.1) + t.1^k • t.2 := by
  obtain ⟨r,hr,he⟩ := remainder p a h
  obtain ⟨k,hk,hp⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr hr)).exists
  let b : ℂ × Vec m → Triple m := fun t => (t.1,t.2,t.1^k)
  let g : ℂ × Vec m → Vec m := fun t => t.2 + t.1^k • r (b t)
  have hb : AnalyticAt ℂ b 0 := analyticAt_fst.prod (analyticAt_snd.prod (analyticAt_fst.fun_pow k))
  have hz : b 0 = 0 := by simp [b,hk.ne']
  have hd : AnalyticAt ℂ (fun t : Triple m => t.1^k • r t) (b 0) := by
    rw [hz]
    exact AnalyticAt.pi hp
  have hg : AnalyticAt ℂ g 0 := analyticAt_snd.fun_add (hd.comp hb)
  have h₀ (v) : g (0,v) = v := by simp [g,hk.ne']
  have hs (z : ℂ) (v) (hu : IsUnit (matrix p (a z))) :
      AlgebraicChart.evaluate p (step p a k z v) = AlgebraicChart.evaluate p (a z) + z^k • g (z,v) := by
    rw [step,he z _ _ hu]
    simp [g,b,smul_add,smul_smul,pow_two,add_assoc]
  have ht := eventually_nhdsWithin_iff.mp hi
  have hn : ∀ᶠ z in 𝓝 (0:ℂ), g (z,0) = 0 := by
    filter_upwards [ht] with z hh
    by_cases e : z = 0
    · rw [e,h₀]
    have hw := hs z 0 (hh e)
    simp only [step,mulVec_zero,smul_zero,add_zero] at hw
    exact (smul_eq_zero.mp (add_eq_left.mp hw.symm)).resolve_left (pow_ne_zero k e)
  obtain ⟨u,hu,hu₀,h₁,h₂⟩ := solve hg h₀ hn
  refine ⟨k,u,hu,hu₀,h₁,?_⟩
  filter_upwards [h₂,(continuous_fst.continuousAt (x := (0:ℂ × Vec m))).eventually ht] with t h' hw he'
  rw [hs _ _ (hw he'),h']

end SharpPeriods.RelativeBetti.DiscMonodromy
