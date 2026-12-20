module

public import PeriodHodgeArcs.Vector

@[expose] public section

/-!
# Meromorphic ratios characterize holomorphic extension in projective space
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

variable {ι : Type} [Fintype ι] (v : ℂ → ι → ℂ)

def Ratios := ∀ i j,MeromorphicAt (fun z => v z i / v z j) 0

theorem projective (hn : ∀ z,∃ j,v z j ≠ 0) : Projective v ↔ Ratios v := by
  constructor
  · rintro ⟨g,hg,_,he⟩ i j
    have h (k) := (analyticAt_pi_iff.mp hg k).meromorphicAt
    apply ((h i).div (h j)).congr
    filter_upwards [he] with z hz
    obtain ⟨c,hc,eq⟩ := hz
    simp only [eq,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc,Pi.div_apply]
  intro h
  have hk : ∃ j,∀ᶠ z in 𝓝[≠] (0:ℂ),v z j ≠ 0 := by
    by_contra e
    have hv (i) : ∀ᶠ z in 𝓝[≠] (0:ℂ),v z i = 0 := by
      rcases (h i i).eventually_eq_zero_or_eventually_ne_zero with a | b
      · exact a.mono fun z hz => by simpa only [div_eq_zero_iff,or_self] using hz
      exact (e ⟨i,b.mono fun z hz k => hz (by rw [k,zero_div])⟩).elim
    obtain ⟨z,hz⟩ := (eventually_all.mpr hv).exists
    obtain ⟨i,hi⟩ := hn z
    exact hi (hz i)
  obtain ⟨j,hj⟩ := hk
  let u := fun z i => v z i / v z j
  have hu : ∀ᶠ z in 𝓝[≠] 0,u z ≠ 0 := hj.mono fun z hz e =>
    one_ne_zero ((div_self hz).symm.trans (congrFun e j))
  obtain ⟨g,hg,h0,he⟩ := remove u (meromorphic_vector u (fun i => h i j)) hu
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [he,hj] with z e hz
  obtain ⟨c,hc,hv⟩ := e
  refine ⟨v z j * c,mul_ne_zero hz hc,?_⟩
  rw [mul_smul,← hv]
  exact funext fun i => (mul_div_cancel₀ _ hz).symm

end SharpPeriods.HodgeArcs
