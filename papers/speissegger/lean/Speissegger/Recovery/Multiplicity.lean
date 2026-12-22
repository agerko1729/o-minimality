module

public import Speissegger.Recovery.Directional
public import DulacOmin.CycleBound
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

/-!
# The finite orders of a definable analytic family are uniformly bounded

For the germ at x consider t times the quotient of f(x+2t) by f(x+t).
The derivative at zero is either zero for the zero germ, or two raised
to the order of the germ. This derivative is definable in the family.
Its countable range is finite by the connected component bound.
-/

noncomputable section
open Set Function Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

def doubling (f : ℝ → ℝ) (x t : ℝ) := t * (f (x+2*t) / f (x+t))

theorem doubling_zero {f : ℝ → ℝ} {x : ℝ} (h : analyticOrderAt f x = ⊤) :
    HasDerivAt (doubling f x) 0 0 := by
  have hx : Tendsto (fun t : ℝ => x+t) (𝓝 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x+t) 0 := continuousAt_const.add continuousAt_id
    simpa using hc.tendsto
  have he : doubling f x =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hx.eventually (analyticOrderAt_eq_top.mp h)] with t ht
    simp [doubling,ht]
  exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he

theorem doubling_finite {f : ℝ → ℝ} {x : ℝ} {n : ℕ} (ha : AnalyticAt ℝ f x)
    (h : analyticOrderAt f x = n) : HasDerivAt (doubling f x) (2^n) 0 := by
  obtain ⟨g,hg,hne,he⟩ := ha.analyticOrderAt_eq_natCast.mp h
  let p := fun t : ℝ => x+2*t
  let q := fun t : ℝ => x+t
  have hp : AnalyticAt ℝ p 0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hq : AnalyticAt ℝ q 0 := analyticAt_const.add analyticAt_id
  have hp0 : p 0 = x := by simp [p]
  have hq0 : q 0 = x := by simp [q]
  let r := fun t : ℝ => (2^n*g (p t))/g (q t)
  have hr : AnalyticAt ℝ r 0 :=
    (analyticAt_const.mul ((hp0.symm ▸ hg).comp hp)).div
      ((hq0.symm ▸ hg).comp hq) (by simpa only [hq0] using hne)
  have hr0 : r 0 = 2^n := by simp only [r,hp0,hq0,mul_div_cancel_right₀ _ hne]
  have hpt : Tendsto p (𝓝 0) (𝓝 x) := hp0 ▸ hp.continuousAt.tendsto
  have hqt : Tendsto q (𝓝 0) (𝓝 x) := hq0 ▸ hq.continuousAt.tendsto
  have he' : doubling f x =ᶠ[𝓝 0] fun t => t*r t := by
    filter_upwards [hpt.eventually he,hqt.eventually he] with t h₁ h₂
    by_cases ht : t = 0
    · simp [doubling,ht]
    change t * (f (p t) / f (q t)) = t*r t
    rw [h₁,h₂,smul_eq_mul,smul_eq_mul,show p t-x=2*t by simp [p],
      show q t-x=t by simp [q],mul_pow,
      show 2^n*t^n*g (p t) = t^n*(2^n*g (p t)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ ht)]
  have hd := (hasDerivAt_id' (0:ℝ)).mul hr.differentiableAt.hasDerivAt
  simpa only [one_mul,zero_mul,add_zero,hr0] using hd.congr_of_eventuallyEq he'

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom}

theorem countable_range_finite {f : A → ℝ}
    (hb : Returns.PlanarBound L) (hf : DefMap L univ f) (hc : (range f).Countable) :
    (range f).Finite := by
  let g := fun a => (f a, (0:ℝ))
  let S := range g
  have hS : Definable L S := by
    simpa only [image_univ] using (hf.pair (DefMap.const (0:ℝ))).image
  obtain ⟨n,hn⟩ := hb (S := {w : ℝ × Plane | w.2 ∈ S}) ((DefMap.var.snd).test hS)
  have hc' : S.Countable :=
    (hc.image (fun x => (x,(0:ℝ)))).mono (by rintro _ ⟨a,rfl⟩; exact ⟨f a,mem_range_self _,rfl⟩)
  have hi : InjOn (connectedComponentIn S) S := by
    intro x hx y hy he
    exact hc'.isTotallyDisconnected _ (connectedComponentIn_subset S x)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) (he.symm ▸ mem_connectedComponentIn hy)
  have hsn : S.encard ≤ n := by
    rw [← hi.encard_image]
    exact hn 0
  exact ((finite_of_encard_le_coe hsn).image Prod.fst).subset
    (by rintro _ ⟨a,rfl⟩; exact ⟨g a,mem_range_self _,rfl⟩)

theorem uniform_order {F : A × ℝ → ℝ} {z : A → ℝ} (hb : Returns.PlanarBound L)
    (hF : DefMap L univ F) (hz : DefMap L univ z)
    (ha : ∀ a, AnalyticAt ℝ (fun y => F (a,y)) (z a)) :
    ∃ d : ℕ, ∀ a (n : ℕ), analyticOrderAt (fun y => F (a,y)) (z a) = n → n ≤ d := by
  let f := fun a y => F (a,y)
  let G := fun w : A × ℝ => doubling (f w.1) (z w.1) w.2
  let r := fun a => deriv (fun t => G (a,t)) 0
  have hg : DefMap L univ G := by
    let p := DefMap.var (T := L) (X := A × ℝ)
    let x := p.fst.map hz
    let f₁ := (p.fst.pair (x.add p.snd)).map hF
    let f₂ := (p.fst.pair (x.add ((DefMap.const (2:ℝ)).smul p.snd))).map hF
    exact p.snd.smul (totalQuotient_definable f₂ f₁)
  let e := fun n : ℕ => (2:ℝ)^n
  have hd (a) : ∃ y ∈ insert 0 (range e), HasDerivAt (fun t => G (a,t)) y 0 := by
    by_cases ht : analyticOrderAt (f a) (z a) = ⊤
    · exact ⟨0,mem_insert _ _,doubling_zero ht⟩
    exact ⟨_,mem_insert_of_mem _ (mem_range_self _),
      doubling_finite (ha a) (Nat.cast_analyticOrderNatAt ht).symm⟩
  have hr : DefMap L univ r :=
    directional_definable hg DefMap.var (DefMap.const 0) (DefMap.const 1)
      (fun a => (hd a).choose_spec.2.differentiableAt)
  have hc : (range r).Countable := ((countable_range e).insert 0).mono (by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hm,hh⟩ := hd a
    exact (show r a = b from hh.deriv).symm ▸ hm)
  have hi : Injective e := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective
  have hs : (e ⁻¹' range r).Finite := (countable_range_finite hb hr hc).preimage hi.injOn
  obtain ⟨d,hbound⟩ := hs.bddAbove
  exact ⟨d,fun a n hn => hbound ⟨a,(doubling_finite (ha a) hn).deriv⟩⟩

end Speissegger.Recovery
