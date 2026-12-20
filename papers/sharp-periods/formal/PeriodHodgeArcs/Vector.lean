module

public import PeriodHodgeArcs.Germ

@[expose] public section

/-!
# Removing common poles and zeros from a meromorphic vector
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

variable {ι : Type} [Fintype ι] (v : ℂ → ι → ℂ)

def Projective := ∃ g : ℂ → ι → ℂ,AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
  ∀ᶠ z in 𝓝[≠] 0,∃ c : ℂ,c ≠ 0 ∧ v z = c • g z

theorem meromorphic_vector (h : ∀ i,MeromorphicAt (fun z => v z i) 0) : MeromorphicAt v 0 := by
  choose n hn using h
  let m := Finset.univ.sup n
  refine ⟨m,AnalyticAt.pi fun i => ?_⟩
  have he : n i ≤ m := Finset.le_sup (Finset.mem_univ i)
  have u := ((analyticAt_id (𝕜:=ℂ) (z:=(0:ℂ))).pow (m - n i)).mul (hn i)
  simpa only [Pi.mul_def,Pi.pow_def,Pi.smul_apply,smul_eq_mul,id_eq,sub_zero,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel he] using u

theorem remove (h : MeromorphicAt v 0) (hne : ∀ᶠ z in 𝓝[≠] 0,v z ≠ 0) : Projective v := by
  obtain ⟨n,hn⟩ := h
  simp only [sub_zero] at hn
  have he : ¬∀ᶠ z in 𝓝 (0:ℂ),z^n • v z = 0 := by
    intro he
    obtain ⟨z,hz,hv,hd⟩ := (eventually_mem_nhdsWithin.and (hne.and (he.filter_mono nhdsWithin_le_nhds))).exists
    exact smul_ne_zero (pow_ne_zero _ (show z ≠ 0 from hz)) hv hd
  obtain ⟨m,g,hg,h0,hem⟩ := hn.exists_eventuallyEq_pow_smul_nonzero_iff.mpr he
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [hem.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z eq hz
  have hv : z ≠ 0 := hz
  refine ⟨(z^n)⁻¹ * z^m,mul_ne_zero (inv_ne_zero (pow_ne_zero _ hv)) (pow_ne_zero _ hv),?_⟩
  rw [sub_zero] at eq
  rw [mul_smul,← eq,inv_smul_smul₀ (pow_ne_zero _ hv)]

end SharpPeriods.HodgeArcs
