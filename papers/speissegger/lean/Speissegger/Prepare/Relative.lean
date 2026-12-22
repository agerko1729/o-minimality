module

public import Speissegger.Terminal.Realize

@[expose] public section

/-! # Relative limits of two tracked quantities on the plane -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type} {U : Generic α} {f g : Point α → ℝ}

theorem tracked_divided (hf : Track U f) (hg : Track U g)
    (hle : ∀ᶠ t in U.filter, |g t| ≤ |f t|) :
    ∃ l, Tendsto (fun t => g t / f t) U.tested (𝓝 l) := by
  have hm : Icc (-1:ℝ) 1 ∈ U.filter.map (g/f) := by
    change ∀ᶠ t in U.filter, -1 ≤ g t / f t ∧ g t / f t ≤ 1
    filter_upwards [hle] with t h
    by_cases hn : f t = 0
    · simp [hn]
    exact abs_le.mp (by rw [abs_div,div_le_one (abs_pos.mpr hn)]; exact h)
  obtain ⟨l,_,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨l,(hg.div hf).lift hl⟩

theorem compare_tracked (hf : Track U f) (hg : Track U g) :
    Tendsto (fun t => g t / f t) U.tested (𝓝 0) ∨
      ∃ l, Tendsto (fun t => f t / g t) U.tested (𝓝 l) := by
  by_cases hh : ∀ᶠ t in U.filter, |g t| ≤ |f t|
  · obtain ⟨l,hl⟩ := tracked_divided hf hg hh
    by_cases h : l = 0
    · exact .inl (h ▸ hl)
    exact .inr ⟨l⁻¹,by simpa only [inv_div] using hl.inv₀ h⟩
  exact .inr (tracked_divided hg hf
    ((Ultrafilter.eventually_not.mpr hh).mono fun _ h => le_of_not_ge h))

theorem tracked_pow (hf : Track U f) (n : ℕ) : Track U (fun x => f x ^ n) := by
  simpa only [zpow_natCast] using hf.zpow (n:ℤ)

theorem project_line {E : Type} {g : Line α → E} {l : Filter E}
    (ht : Tendsto (fun x => g (project x)) U.tested l) : Tendsto g U.line l :=
  fun _ h => (ht.eventually h).filter_mono U.tested_le

end Speissegger.Prepare
