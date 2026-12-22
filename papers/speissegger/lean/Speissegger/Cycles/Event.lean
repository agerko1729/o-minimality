module

public import Speissegger.Cycles.Transverse
public import Dulac.Dynamics.Passage

@[expose] public section

/-! # Local analytic coordinates on every selected section -/

noncomputable section
open Set Filter Topology Function Dulac
namespace Speissegger.Cycles

set_option autoImplicit false

variable {X : Plane → Plane} {S : Set Plane} {x : Plane}

theorem Section.parameter (h : Section X S) (hx : x ∈ S) :
    ∃ f : ℝ → Plane, AnalyticAt ℝ f x.1 ∧ f x.1 = x ∧
      (∀ᶠ u in 𝓝 x.1, f u ∈ S ∧ (f u).1 = u) ∧ det (X x) (deriv f x.1) ≠ 0 := by
  obtain ⟨I,σ,ho,_,ha,_,rfl,hv⟩ := h
  obtain ⟨r,hr,he⟩ := hx
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := fun w : ℝ × ℝ => (σ w.2).1-w.1
  have hs := ha r hr
  have hd := hs.differentiableAt.hasDerivAt
  have hj : AnalyticAt ℝ G (x.1,r) :=
    ((analyticAt_fst.comp hs).comp_of_eq analyticAt_snd rfl).sub analyticAt_fst
  have hg : HasDerivAt (fun t => G (x.1,t)) (deriv σ r).1 r :=
    (L.hasFDerivAt.comp_hasDerivAt r hd).sub_const x.1
  obtain ⟨τ,hτ,ht,hsol,_⟩ := analytic_event hj (hg.deriv.symm ▸ (hv _ hr).1.ne')
  have hi : ∀ᶠ u in 𝓝 x.1, τ u ∈ I := ht.continuousAt (ho.mem_nhds (hτ.symm ▸ hr))
  let f := σ ∘ τ
  have hnear : ∀ᶠ u in 𝓝 x.1, f u ∈ σ '' I ∧ (f u).1 = u := by
    filter_upwards [hsol,hi] with u hu hm
    refine ⟨mem_image_of_mem _ hm,?_⟩
    change (σ (τ u)).1-u = (σ r).1-x.1 at hu
    rw [he,sub_self,sub_eq_zero] at hu
    exact hu
  refine ⟨f,hs.comp_of_eq ht hτ,(congrArg σ hτ).trans he,hnear,?_⟩
  have hd' : HasDerivAt σ (deriv σ r) (τ x.1) := by rwa [hτ]
  have hdd : HasDerivAt f (deriv τ x.1 • deriv σ r) x.1 :=
    hd'.scomp x.1 ht.differentiableAt.hasDerivAt
  have h₁ : HasDerivAt (fun t => (f t).1) 1 x.1 :=
    (hasDerivAt_id x.1).congr_of_eventuallyEq (hnear.mono fun _ h => h.2)
  have hh := (L.hasFDerivAt.comp_hasDerivAt _ hdd).unique h₁
  have hn : deriv τ x.1 ≠ 0 := by
    intro hz
    rw [hz,zero_smul,map_zero] at hh
    exact zero_ne_one hh
  have hm : det (X x) (deriv f x.1) = deriv τ x.1 * det (X (σ r)) (deriv σ r) := by
    rw [hdd.deriv,he]
    dsimp [det]
    ring
  rw [hm]
  exact mul_ne_zero hn (hv _ hr).2

theorem Section.abscissa (h : Section X S) (hx : x ∈ S) {U : Set Plane} (hU : U ∈ 𝓝 x) :
    ∀ᶠ u in 𝓝 x.1, ∀ z ∈ S, z.1 = u → z ∈ U := by
  obtain ⟨f,hf,hx,hn,_⟩ := h.parameter hx
  filter_upwards [hn,hf.continuousAt (hx.symm ▸ hU)] with t ht hm
  intro z hz he
  exact (h.project hz ht.1 (he.trans ht.2.symm)).symm ▸ hm

theorem Section.event (h : Section X S) (hx : x ∈ S) :
    ∃ g : Plane → ℝ, AnalyticAt ℝ g x ∧ fderiv ℝ g x (X x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, g z = g x → z ∈ S := by
  obtain ⟨f,hf,he,hn,hdet⟩ := h.parameter hx
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R := ContinuousLinearMap.snd ℝ ℝ ℝ
  let g := fun z : Plane => z.2-(f z.1).2
  have hg : AnalyticAt ℝ g x := analyticAt_snd.sub ((analyticAt_snd.comp hf).comp analyticAt_fst)
  have h₀ : g x = 0 := by simp only [g,he,sub_self]
  have hv : HasDerivAt (fun t => (f t).1) 1 x.1 :=
    (hasDerivAt_id x.1).congr_of_eventuallyEq (hn.mono fun _ h => h.2)
  have hd := hf.differentiableAt.hasDerivAt
  have h₁ : (deriv f x.1).1 = 1 := (L.hasFDerivAt.comp_hasDerivAt _ hd).unique hv
  refine ⟨g,hg,?_,?_⟩
  · have ht := R.hasFDerivAt.sub ((R.hasFDerivAt.comp_hasDerivAt _ hd).hasFDerivAt.comp x L.hasFDerivAt)
    have heq : fderiv ℝ g x (X x) = (X x).2 - (X x).1 * (deriv f x.1).2 :=
      congrArg (fun p : Plane →L[ℝ] ℝ => p (X x)) ht.fderiv
    rw [heq]
    intro hz
    apply hdet
    rw [det,h₁,mul_one]
    linarith
  filter_upwards [continuousAt_fst.tendsto.eventually hn] with z hz
  intro h
  rw [h₀] at h
  have he : z = f z.1 := Prod.ext hz.2.symm (sub_eq_zero.mp h)
  exact he.symm ▸ hz.1

end Speissegger.Cycles
