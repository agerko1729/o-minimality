module

public import PeriodPureSurface.Calculus

@[expose] public section

/-! # Integration by parts with a compactly supported weight on the complex plane. -/

noncomputable section

open Set Function Filter Complex MeasureTheory
open scoped Classical Topology
namespace SharpPeriods.PureSurface

variable {f g : ℂ → ℝ} {a : ℂ → Cov} {z : ℂ}

theorem integrable {s : Set ℂ} (hs : IsCompact s) (hc : ∀x∈s,ContinuousAt f x)
    (hz : ∀x∉s,f x=0) : Continuous f ∧ Integrable f := by
  have b : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases e : x∈s
    · exact hc x e
    have t : f=ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hs.isClosed.isOpen_compl.mem_nhds e] with y h
      exact hz y h
    exact continuousAt_const.congr_of_eventuallyEq t
  exact ⟨b,b.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hs
    (fun x h => by by_contra p; exact h (hz x p)))⟩

theorem derivative (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) (v : ℂ) :
    Integrable (fun z => fderiv ℝ f z v) ∧ (∫z,fderiv ℝ f z v)=0 := by
  have hc := (h.fderiv_right (m:=0) (by simp)).continuous.clm_apply (continuous_const (y:=v))
  have i : Integrable (fun z => fderiv ℝ f z v) := hc.integrable_of_hasCompactSupport (k.fderiv_apply ℝ v)
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ => (1:ℝ)) (g:=f) (v:=v) (by simp) (by simpa using i)
    (by simpa using h.continuous.integrable_of_hasCompactSupport (μ:=volume) k)
    (fun _ _ => differentiableAt_const _) (fun x _ => h.differentiable one_ne_zero x)
  exact ⟨i,by simpa using e⟩

theorem curl_zero (h : ContDiff ℝ 1 a) (k : HasCompactSupport a) : (∫z,curl a z)=0 := by
  have q (v w : ℂ) : Integrable (fun z => fderiv ℝ a z v w) ∧ (∫z,fderiv ℝ a z v w)=0 := by
    let l := ContinuousLinearMap.apply ℝ ℝ w
    have c := derivative (l.contDiff.comp h)
      (HasCompactSupport.of_support_subset_isCompact k (fun x hx =>
        subset_tsupport a (fun e => hx (show l (a x)=0 by rw [e,map_zero])))) v
    have eq (z : ℂ) : fderiv ℝ (l ∘ a) z v=fderiv ℝ a z v w := by
      rw [fderiv_comp _ l.differentiableAt (h.differentiable one_ne_zero z),l.fderiv];rfl
    simpa only [eq] using c
  rw [show (∫z,curl a z)=(∫z,fderiv ℝ a z 1 I - fderiv ℝ a z I 1) from rfl,
    integral_sub (q 1 I).1 (q I 1).1,(q 1 I).2,(q I 1).2,sub_self]

theorem wedge_cont {b : ℂ → Cov} (h : ContinuousAt a z) (k : ContinuousAt b z) :
    ContinuousAt (fun z => wedge (a z) (b z)) z :=
  ((h.clm_apply continuousAt_const).mul (k.clm_apply continuousAt_const)).sub
    ((h.clm_apply continuousAt_const).mul (k.clm_apply continuousAt_const))




theorem off {z : ℂ} (h : z∉tsupport f) : f z=0 ∧ fderiv ℝ f z=0 :=
  ⟨image_eq_zero_of_notMem_tsupport h,image_eq_zero_of_notMem_tsupport
    (fun he => h (tsupport_fderiv_subset ℝ he))⟩

def exterior (f : ℂ → ℝ) (a : ℂ → Cov) (z : ℂ) := wedge (fderiv ℝ f z) (a z)

theorem exterior_off {z : ℂ} (h : z∉tsupport f) : exterior f a z=0 := by
  simp [exterior,(off h).2,wedge]

theorem exterior_cont {z : ℂ} (hf : ContDiffAt ℝ 1 f z) (ha : ContinuousAt a z) :
    ContinuousAt (exterior f a) z :=
  wedge_cont (hf.fderiv_right (m:=0) (by simp)).continuousAt ha

theorem by_parts (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (ha : ∀x∈tsupport f,ContDiffAt ℝ 1 a x) :
    Continuous (fun z => f z*curl a z) ∧ Integrable (fun z => f z*curl a z) ∧
      (∫z,f z*curl a z) + (∫z,exterior f a z)=0 := by
  let b := fun z => f z • a z
  have hb (x : ℂ) : ContDiffAt ℝ 1 b x ∧ curl b x=f x*curl a x+exterior f a x := by
    by_cases p : x∈tsupport f
    · exact ⟨hf.contDiffAt.smul (ha x p),
        curl_smul (hf.differentiable one_ne_zero x) ((ha x p).differentiableAt one_ne_zero)⟩
    have eq : b =ᶠ[𝓝 x] (fun _ => 0) := (notMem_tsupport_iff_eventuallyEq.mp p).mono
      fun y e => by simp [b,e]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq eq,?_⟩
    simp [curl,eq.fderiv_eq,(off p).1,exterior_off p]
  have k : HasCompactSupport b := HasCompactSupport.of_support_subset_isCompact hc
    (fun z h => by by_contra p; exact h (by simp [b,(off p).1]))
  have c := integrable (f:=fun z => f z*curl a z) hc
    (fun x p => hf.continuous.continuousAt.mul (curl_cont (ha x p))) (fun x p => by rw [(off p).1,zero_mul])
  have d := integrable (f:=exterior f a) hc
    (fun x p => exterior_cont hf.contDiffAt (ha x p).continuousAt) (fun _ p => exterior_off p)
  refine ⟨c.1,c.2,?_⟩
  rw [←integral_add c.2 d.2,show (fun z => f z*curl a z+exterior f a z)=curl b from
    funext fun x => (hb x).2.symm]
  exact curl_zero (contDiff_iff_contDiffAt.mpr fun x => (hb x).1) k

end SharpPeriods.PureSurface
