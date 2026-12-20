module

public import PeriodRelativeBettiNerve.Small

@[expose] public section

/-!
# Local exactness glues across open unions by induction on total degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Cycles.Chains
open scoped Classical

namespace Over

variable {D : Object} {Y : TopCat.{0}} (p : Over D Y) {U V W : Set Y} {z : D.chains.V} {k : ℤ}

theorem separate (h : p.covered U V z) (hz : z ∈ D.chains.grade k) :
    ∃ a ∈ D.chains.grade k, a ∈ p.window U ∧ z-a ∈ p.window V := by
  have he (i j : ℕ) : ∃ a ∈ supports (within (p.p i ⁻¹' U) j),
      z i j - a ∈ supports (within (p.p i ⁻¹' V) j) ∧ (z i j = 0 → a = 0) := by
    by_cases e : z i j = 0
    · exact ⟨0,Submodule.zero_mem _,by simp [e],fun _ => rfl⟩
    obtain ⟨a,ha,b,hb,hh⟩ := Submodule.mem_sup.mp (h i j)
    exact ⟨a,ha,by rwa [← hh,add_sub_cancel_left],fun h => (e h).elim⟩
  choose a ha hb hh using he
  exact ⟨a,fun i j h => hh i j (hz i j h),ha,hb⟩

theorem solve_pair (h : p.fills (k-1) (U ∩ V) (U ∩ V)) (hu : p.fills k U W) (hv : p.fills k V W)
    (hz : z ∈ D.chains.cycles k) (hc : p.covered U V z) :
    ∃ a ∈ D.chains.grade (k+1), a ∈ p.window W ∧ D.chains.d a = z := by
  obtain ⟨a,ha,hu',hv'⟩ := p.separate hc hz.1
  have hr : D.chains.d a ∈ p.window (U ∩ V) := by
    apply p.meet (p.lowers hu')
    rw [show D.chains.d a = -D.chains.d (z-a) by rw [map_sub,show D.chains.d z = 0 from hz.2,zero_sub,neg_neg]]
    exact Submodule.neg_mem _ (p.lowers hv')
  obtain ⟨r,hr,hs,he⟩ := h _ ⟨D.chains.lowers ha,D.chains.square _⟩ hr
  rw [sub_add_cancel] at hr
  have hb : a-r ∈ D.chains.cycles k := ⟨Submodule.sub_mem _ ha hr,by
    change D.chains.d (a-r) = 0
    rw [map_sub,he,sub_self]⟩
  obtain ⟨x,hx,hx',ex⟩ := hu _ hb (Submodule.sub_mem _ hu' (p.mono inter_subset_left hs))
  have hy : z-(a-r) ∈ p.window V := by
    rw [show z-(a-r) = z-a+r by abel]
    exact Submodule.add_mem _ hv' (p.mono inter_subset_right hs)
  obtain ⟨y,hy,hy',ey⟩ := hv _ (Submodule.sub_mem _ hz hb) hy
  exact ⟨y+x,Submodule.add_mem _ hy hx,Submodule.add_mem _ hy' hx',by rw [map_add,ex,ey,sub_add_cancel]⟩

theorem union (h : p.fills (k-1) (U ∩ V) (U ∩ V)) (hu : p.fills k U W) (hv : p.fills k V W)
    (hw : U ∪ V ⊆ W) (ho : IsOpen U) (hp : IsOpen V) : p.fills k (U ∪ V) W := by
  intro z hz hc
  obtain ⟨x,hx,hg,a,ha,ht,he⟩ := p.small ho hp hz hc
  obtain ⟨b,hb,hs,hf⟩ := p.solve_pair h hu hv hx hg
  exact ⟨a+b,Submodule.add_mem _ ha hb,Submodule.add_mem _ (p.mono hw ht) hs,by rw [map_add,he,hf,sub_add_cancel]⟩

end Over

end SharpPeriods.Hyperdescent
