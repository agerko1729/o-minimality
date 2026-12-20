module

public import PeriodPureSurface

@[expose] public section

/-! # Smoothing local period potentials without changing their differences. -/

noncomputable section

open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PurePositive
open PureSurface

variable {X J : Type} [TopologicalSpace X]

def cross (u v : ℂ) := u.re*v.im-u.im*v.re

def normalize (a : X → ℂ) (p : X → ℝ) (x y : X) := p y-p x+cross (a x) (a y)

structure Branches (c : J → Chart X) where
  f : J → X → ℂ
  analytic : ∀i z,z∈(c i).source → AnalyticAt ℂ (f i ∘ c i) z
  agrees : ∀i j x,x∈(c i).target → x∈(c j).target →
    ∀ᶠy in 𝓝 x,f i y-f i x=f j y-f j x

variable {c : J → Chart X} (a : Branches c)
def Compatible (p : J → X → ℝ) := ∀i j x,x∈(c i).target → x∈(c j).target →
  normalize (a.f i) (p i) x =ᶠ[𝓝 x] normalize (a.f j) (p j) x

namespace Branches
abbrev F (i : J) := a.f i ∘ c i
abbrev R (i : J) := re ∘ a.F i
abbrev S (i : J) := im ∘ a.F i

variable {i j : J} {z : ℂ}

theorem smooth (h : z∈(c i).source) : ContDiffAt ℝ 2 (a.F i) z :=
  ((a.analytic i z h).contDiffAt (n:=2)).restrict_scalars ℝ

theorem re (h : z∈(c i).source) : ContDiffAt ℝ 2 (a.R i) z :=
  reCLM.contDiff.contDiffAt.comp _ (a.smooth h)
theorem im (h : z∈(c i).source) : ContDiffAt ℝ 2 (a.S i) z :=
  imCLM.contDiff.contDiffAt.comp _ (a.smooth h)

theorem across (h : z∈domain (c i) (c j)) :
    a.f j ∘ c i =ᶠ[𝓝 z] fun w => a.F i w + (a.f j (c i z)-a.F i z) := by
  have k := a.agrees i j _ ((c i).map_source h.1) h.2
  filter_upwards [((c i).continuousAt h.1).eventually k] with w hw
  dsimp only [comp_apply,F]
  linear_combination -hw

theorem diff_across (hc : Conformal c) (h : z∈domain (c i) (c j)) :
    deriv (a.F i) z = deriv (a.F j) (trans (c i) (c j) z) * deriv (trans (c i) (c j)) z := by
  have e := (near h (a.f j)).symm.trans (a.across h)
  have t := e.deriv_eq
  rw [deriv_add_const,deriv_comp _ (a.analytic j _ (next h)).differentiableAt
    (hc i j z h).differentiableAt] at t
  exact t.symm

theorem smooth_difference (h : z∈domain (c i) (c j)) {p : J → X → ℝ}
    (hp : Compatible a p) : ContDiffAt ℝ 2 (fun w => p i (c i w)-p j (c i w)) z := by
  let x := c i z
  have b := hp i j x ((c i).map_source h.1) h.2
  have k : ContDiffAt ℝ 2 (a.f j ∘ c i) z :=
    ((a.smooth h.1).add contDiffAt_const).congr_of_eventuallyEq (a.across h)
  have d (t : ℂ) (f : ℂ → ℂ) (e : ContDiffAt ℝ 2 f z) :
      ContDiffAt ℝ 2 (fun w => cross t (f w)) z :=
    (contDiffAt_const.mul (imCLM.contDiff.contDiffAt.comp _ e)).sub
      (contDiffAt_const.mul (reCLM.contDiff.contDiffAt.comp _ e))
  have g : ContDiffAt ℝ 2 (fun w => (p i x-p j x) + cross (a.f j x) (a.f j (c i w)) -
      cross (a.f i x) (a.f i (c i w))) z := (contDiffAt_const.add (d _ _ k)).sub (d _ _ (a.smooth h.1))
  refine g.congr_of_eventuallyEq ?_
  filter_upwards [((c i).continuousAt h.1).eventually b] with w hw
  unfold normalize at hw
  linarith

end Branches

variable (hc : Conformal c)
  (p : J → X → ℝ) (hp : Compatible a p)
include hc hp

theorem smooth [CompactSpace X] [T2Space X] (cov : ∀x,∃i,x∈(c i).target) :
    ∃u, Compatible a u ∧ ∀i,Local (c i) (u i) := by
  obtain ⟨s,q,⟨r⟩⟩ := partition hc cov
  let u (i : J) (x : X) := ∑j,r.w j x*(p i x-p (q j) x)
  have e (i) (x) : u i x = p i x - ∑j,r.w j x*p (q j) x := by
    simp only [u,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,r.cover,one_mul]
  refine ⟨u,fun i j x hi hj => ?_,fun i z hz => ?_⟩
  · filter_upwards [hp i j x hi hj] with y hy
    unfold normalize at *
    rw [e,e,e,e]
    linarith
  refine ContDiffAt.sum (fun j (_ : j∈Finset.univ) => ?_)
  by_cases h : c i z∈tsupport (r.w j)
  · have k : z∈domain (c i) (c (q j)) := ⟨hz,r.supports j h⟩
    exact ((transition k (hc i (q j) z k) (r.local' j j)).1).mul (a.smooth_difference k hp)
  refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [locally_zero hz h] with w hw
  exact (congrArg (fun t => t*_) hw).trans (zero_mul _)

end SharpPeriods.PurePositive
