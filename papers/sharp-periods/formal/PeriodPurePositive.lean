module

public import PeriodPurePositive.Branches

@[expose] public section

/-! # The area obstruction for multivalued holomorphic primitives on a compact complex curve. -/

noncomputable section

open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PurePositive
open PureSurface

variable {X J : Type} [TopologicalSpace X]

variable {c : J → Chart X} (a : Branches c) (p : J → X → ℝ)

def localForm (i : J) := contact (p i ∘ c i) (a.R i) (a.S i)

theorem density {i z} (hz : z∈(c i).source) (h : Local (c i) (p i)) :
    ContDiffAt ℝ 1 (localForm a p i) z ∧ curl (localForm a p i) z=2*normSq (deriv (a.F i) z) := by
  have t := contact_curl (h z hz) (a.re hz) (a.im hz)
  exact ⟨t.1,t.2.trans (congrArg (fun x => 2*x) (area (a.analytic i z hz).differentiableAt))⟩

theorem read {i z} (hz : z∈(c i).source) (h : Local (c i) (p i)) :
    HasFDerivAt (normalize (a.f i) (p i) (c i z) ∘ c i) (localForm a p i z) z := by
  have u := ((h z hz).differentiableAt (by norm_num)).hasFDerivAt.sub_const (p i (c i z))
  have v := ((a.im hz).differentiableAt (by norm_num)).hasFDerivAt.const_mul (a.R i z)
  have w := ((a.re hz).differentiableAt (by norm_num)).hasFDerivAt.const_mul (a.S i z)
  change HasFDerivAt _ (fderiv ℝ (p i ∘ c i) z + a.R i z • fderiv ℝ (a.S i) z -
    a.S i z • fderiv ℝ (a.R i) z) _
  rw [add_sub_assoc]
  exact u.add (v.sub w)

def form (hc : Conformal c) (hp : Compatible a p) (h : ∀i,Local (c i) (p i)) : Form c where
  a := localForm a p
  smooth i _ z := (density a p z (h i)).1
  change i j z hz := by
    let x := c i z
    let u := fun k => normalize (a.f k) (p k) x
    let g := trans (c i) (c j)
    have t : u i ∘ c i =ᶠ[𝓝 z] u j ∘ c i :=
      ((c i).continuousAt hz.1).eventually (hp i j x ((c i).map_source hz.1) hz.2)
    have e := t.trans (near hz (u j))
    have l := read a p hz.1 (h i)
    have r := read a p (next hz) (h j)
    rw [same hz] at r
    have d := ((hc i j z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt
    exact l.unique ((r.comp z d).congr_of_eventuallyEq e)

theorem vanish [CompactSpace X] [T2Space X] (hc : Conformal c) (cov : ∀x,∃i,x∈(c i).target)
    (hp : Compatible a p) (i : J) (z : ℂ) (hz : z∈(c i).source) : deriv (a.F i) z=0 := by
  obtain ⟨u,k,h⟩ := smooth a hc p hp cov
  let f := form a u hc k h
  have e (j) (x) (hx : x∈(c j).source) : curl (f.a j) x=2*normSq (deriv (a.F j) x) :=
    (density a u hx (h j)).2
  obtain ⟨j,hj,t⟩ := obstruction c hc cov f (fun j x hx => by rw [e _ _ hx]; exact mul_nonneg zero_le_two (normSq_nonneg _)) (c i z)
  rw [e _ _ ((c j).map_target hj),mul_eq_zero] at t
  have r : deriv (a.F j) (trans (c i) (c j) z)=0 := normSq_eq_zero.mp (t.resolve_left two_ne_zero)
  rw [a.diff_across hc (show z∈domain (c i) (c j) from ⟨hz,hj⟩),r,zero_mul]


theorem local_constant {f : X → ℂ} {d : Chart X} {x : X} (hx : x∈d.target)
    (h : ∀ᶠz in 𝓝 (d.symm x),DifferentiableAt ℂ (f ∘ d) z ∧ deriv (f ∘ d) z=0) :
    ∀ᶠy in 𝓝 x,f y=f x := by
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp h
  have t : ∀ᶠz in 𝓝 (d.symm x),f (d z)=f x := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
    have b := Metric.isOpen_ball.is_const_of_deriv_eq_zero Metric.isPreconnected_ball
      (fun _ h => (k h).1.differentiableWithinAt) (fun _ h => (k h).2) hz (Metric.mem_ball_self hr)
    exact b.trans (congrArg f (d.right_inv hx))
  filter_upwards [d.open_target.mem_nhds hx,(d.symm.continuousAt hx).eventually t] with y hy e
  rwa [d.right_inv hy] at e

theorem constant [CompactSpace X] [T2Space X] {c : J → Chart X} (a : Branches c)
    (hc : Conformal c) (cov : ∀x,∃i,x∈(c i).target) (p : J → X → ℝ) (hp : Compatible a p)
    (i : J) (x : X) (h : x∈(c i).target) : ∀ᶠy in 𝓝 x, a.f i y=a.f i x := by
  refine local_constant h ?_
  filter_upwards [(c i).open_source.mem_nhds ((c i).map_target h)] with z hz
  exact ⟨(a.analytic _ _ hz).differentiableAt,vanish a p hc cov hp i z hz⟩

structure Claims : Prop where
  vanish : ∀ {X J : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (c : J → Chart X)
    (a : Branches c), Conformal c → (∀x,∃i,x∈(c i).target) → ∀p,Compatible a p →
      (∀i z,z∈(c i).source → deriv (a.F i) z=0) ∧ (∀i x,x∈(c i).target → ∀ᶠy in 𝓝 x,a.f i y=a.f i x)

theorem verified : Claims where
  vanish _ a hc cov p hp := ⟨vanish a p hc cov hp,constant a hc cov p hp⟩

end SharpPeriods.PurePositive
