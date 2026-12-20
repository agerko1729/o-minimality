module

public import PeriodPureDisk.Area
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-! # The isotropy of holomorphic period classes -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureDisk
open Filter Function Cycles.Chains Cycles.Transport PureCup PureSurface
variable {X : TopCat.{0}} {n : ℕ}

variable {C:Atlas X} (a b:PurePositive.Branches C.chart)

def Antiderivatives (l:X→X→ℂ) := ∀i z,z∈(C.chart i).source →
  HasDerivAt (l i ∘ C.chart i) (a.F i z * deriv (b.F i) z) z

theorem primitive_product (h:∀i,Round (C.chart i)) : ∃l,Antiderivatives a b l := by
  have k (i:X) : ∃s:X→ℂ,∀z∈(C.chart i).source,HasDerivAt (s ∘ C.chart i) (a.F i z * deriv (b.F i) z) z := by
    obtain ⟨o,r,er⟩ := h i
    have t : DifferentiableOn ℂ (fun z=>a.F i z * deriv (b.F i) z) (Metric.ball o r) := by
      rw [←er]
      exact fun z hz=>((a.analytic i z hz).mul (b.analytic i z hz).deriv).differentiableAt.differentiableWithinAt
    obtain ⟨u,hu⟩ := t.isExactOn_ball
    rw [←er] at hu
    refine ⟨u ∘ (C.chart i).symm,fun z hz=> (hu z hz).congr_of_eventuallyEq ?_⟩
    filter_upwards [(C.chart i).open_source.mem_nhds hz] with w hw
    exact congrArg u ((C.chart i).left_inv hw)
  choose l hl using k
  exact ⟨l,hl⟩

def transition (l:X→X→ℂ) (i j x:X) := l i x-l j x-(a.f i x-a.f j x)*b.f i x

theorem transition_constant {l:X→X→ℂ} (hl:Antiderivatives a b l) {i j x:X}
    (hi:x∈(C.chart i).target) (hj:x∈(C.chart j).target) :
    ∀ᶠy in 𝓝 x,transition a b l i j y=transition a b l i j x := by
  let d:=C.chart i
  let e:=C.chart j
  have h:d.symm x∈domain d e:=⟨d.map_target hi,by change d (d.symm x)∈e.target; rwa [d.right_inv hi]⟩
  refine PurePositive.local_constant hi ?_
  filter_upwards [(trans d e).open_source.mem_nhds h] with z hz
  change z∈domain (C.chart i) (C.chart j) at hz
  have t:HasDerivAt (l j ∘ d) (a.f j (d z)*deriv (b.F i) z) z:=by
    have p:=(hl j _ (next hz)).comp z (C.compatible i j z hz).differentiableAt.hasDerivAt
    rw [mul_assoc,←b.diff_across C.compatible hz,
      show a.F j (trans (C.chart i) (C.chart j) z)=a.f j (d z) from congrArg (a.f j) (same hz)] at p
    exact p.congr_of_eventuallyEq (near hz _)
  have u:HasDerivAt (fun w=>a.f i (d w)-a.f j (d w)) 0 z:=by
    refine (hasDerivAt_const z (a.f i (d z)-a.f j (d z))).congr_of_eventuallyEq ?_
    filter_upwards [(d.continuousAt hz.1).eventually (a.agrees i j _ (d.map_source hz.1) hz.2)] with w hw
    linear_combination hw
  have v:HasDerivAt (transition a b l i j ∘ d) 0 z:=by
    have w:=((hl i z hz.1).fun_sub t).fun_sub (u.fun_mul (b.analytic i z hz.1).differentiableAt.hasDerivAt)
    change HasDerivAt (transition a b l i j ∘ d)
      (a.f i (d z)*deriv (b.F i) z-a.f j (d z)*deriv (b.F i) z-
        (0*b.f i (d z)+(a.f i (d z)-a.f j (d z))*deriv (b.F i) z)) z at w
    simpa only [zero_mul,zero_add,sub_mul,sub_self] using w
  exact ⟨v.differentiableAt,v.deriv⟩

def localEdge (l:X→X→ℂ) (g:Raw X 1) (i:X) := base (a.f i) g - delta (l i)

theorem agrees {f g:Raw X 1} (hf:∀i,Pulls f (a.f i) (C.chart i).target)
    (hg:∀i,Pulls g (b.f i) (C.chart i).target) {l:X→X→ℂ} (hl:Antiderivatives a b l)
    {σ:Simp X 1} {i j:X} (hi:σ∈within (C.chart i).target 1) (hj:σ∈within (C.chart j).target 1) :
    localEdge a l g i σ = localEdge a l g j σ := by
  have v := (hf i _ hi).symm.trans (hf j _ hj)
  have e := along σ (fun z=>transition_constant a b hl (hi z) (hj z))
  simp only [localEdge,Pi.sub_apply,base,hg _ _ hi,delta,transition] at *
  linear_combination -e-b.f i (atV σ 1)*v

theorem isotropic [CompactSpace X] {D:Atlas X} {x y:V X 1} (h:Holomorphic D x)
    (p:Holomorphic D y) : cup X x y=0 := by
  obtain ⟨f,hf,af⟩ := h
  obtain ⟨g,hg,ag⟩ := p
  obtain ⟨C,hC,a,b,ha,hb⟩ := refine_pair af ag
  obtain ⟨l,hl⟩ := primitive_product a b hC
  let u:Raw X 1:=fun σ=>if t:∃i,σ∈within (C.chart i).target 1 then localEdge a l g t.choose σ else 0
  have eu {i:X} {σ:Simp X 1} (e:σ∈within (C.chart i).target 1) : u σ=localEdge a l g i σ:=by
    have t:∃j,σ∈within (C.chart j).target 1:=⟨i,e⟩
    rw [show u σ=localEdge a l g t.choose σ from dite_eq_left t]
    exact agrees a b ha hb hl t.choose_spec e
  refine unique_small (reads hf hg) ((exact_iff _).mpr ⟨u,rfl⟩)
    fun i => ⟨_,(C.chart i).open_target.mem_nhds (C.center i),fun σ hσ=>?_⟩
  rw [three,eu (face_in hσ 0),eu (face_in hσ 1),eu (face_in hσ 2),←three,localEdge,
    difference,(coboundary (l i)).closed,Pi.zero_apply,sub_zero,base_formula (ha i) hg.closed hσ]

end SharpPeriods.PureDisk
