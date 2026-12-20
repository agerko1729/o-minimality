module

public import PeriodApparentArcs.Theorem

@[expose] public section

/-!
# Local connectivity of complements of analytic hypersurfaces
-/

namespace SharpPeriods.ApparentComplement

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Paths avoiding countably many points of a complex line
-/

section cxBend

open scoped Classical Topology
def bend (a : ℝ) (t : unitInterval) : ℂ := (t.val : ℂ) + ((a*(t.val*(1-t.val)) : ℝ) : ℂ) * Complex.I

theorem bend_source (a : ℝ) : bend a 0 = 0 := by simp [bend]
theorem bend_target (a : ℝ) : bend a 1 = 1 := by simp [bend]

theorem bend_continuous : Continuous (fun x : ℝ × unitInterval => bend x.1 x.2) := by
  unfold bend
  fun_prop

def route (a : ℝ) : Path (0 : ℂ) 1 :=
  ⟨⟨bend a,bend_continuous.comp (continuous_const.prodMk continuous_id)⟩,bend_source a,bend_target a⟩

def height (z : ℂ) := z.im / (z.re * (1-z.re))

theorem recover (a : ℝ) (t : unitInterval) (ht : t ≠ 0) (ht' : t ≠ 1) :
    height (bend a t) = a := by
  have hn : t.val * (1-t.val) ≠ 0 := mul_ne_zero (fun h => ht (Subtype.ext h))
    (fun h => ht' (Subtype.ext (sub_eq_zero.mp h).symm))
  simpa only [height,bend,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.I_re,mul_one,mul_zero,zero_add,add_zero,Complex.add_re,Complex.mul_re,sub_zero] using
    mul_div_cancel_right₀ a hn

theorem avoid {U Z : Set ℂ} (ho : IsOpen U) (hu : ∀ t : unitInterval, (t.val : ℂ) ∈ U)
    (hZ : Z.Countable) (h₀ : 0 ∉ Z) (h₁ : 1 ∉ Z) : JoinedIn (U \ Z) 0 1 := by
  have h : ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ (univ : Set unitInterval), bend a t ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    apply bend_continuous.continuousAt.eventually
    apply ho.eventually_mem
    simpa [bend] using hu t
  obtain ⟨a,ha,hu⟩ := ((hZ.image height).dense_compl ℝ).inter_nhds_nonempty h
  refine ⟨route a,fun t => ⟨hu t trivial,fun hz => ?_⟩⟩
  by_cases h0 : t = 0
  · rw [h0,(route a).source] at hz; exact h₀ hz
  by_cases h1 : t = 1
  · rw [h1,(route a).target] at hz; exact h₁ hz
  exact ha ⟨_,hz,recover a t h0 h1⟩

end cxBend

/-!
## Local connectivity of complements of analytic hypersurfaces
-/

section cxConnect

open scoped Classical Topology
open SharpLN.LN

theorem count_zeros {U : Set ℂ} {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f U) (hc : IsPreconnected U)
    {x} (hx : x ∈ U) (hn : f x ≠ 0) : {z | z ∈ U ∧ f z = 0}.Countable := by
  let Z := {z | z ∈ U ∧ f z = 0}
  have hz : IsDiscrete Z := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro z hz
    rcases (h z hz.1).eventually_eq_or_eventually_ne (analyticAt_const (v := 0)) with he | he
    · exact (hn (h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz.1 he hx)).elim
    apply Filter.empty_mem_iff_bot.mp
    exact Filter.mem_inf_principal.mpr (he.mono fun _ hw h => hw h.2)
  have := hz.to_subtype
  exact Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := Z))

variable {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ}

theorem joined (hc : Convex ℝ U) (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U) {x y : Space n}
    (hx : x ∈ U) (hy : y ∈ U) (hfx : f x ≠ 0) (hfy : f y ≠ 0) :
    JoinedIn {z | z ∈ U ∧ f z ≠ 0} x y := by
  let g := fun z : ℂ => x + z • (y - x)
  have h₀ : g 0 = x := by simp [g]
  have h₁ : g 1 = y := by simp [g]
  have hg (z : ℂ) : AnalyticAt ℂ g z := by unfold g; fun_prop
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun z => (hg z).continuousAt)
  let V := g ⁻¹' U
  have hv : Convex ℝ V := by
    intro a ha b hb c d hd he hh
    change g (c • a + d • b) ∈ U
    have h : g (c • a + d • b) = c • g a + d • g b := by
      simp only [g,add_smul,smul_assoc,smul_add]
      rw [add_add_add_comm,← add_smul,hh,one_smul]
    rw [h]
    exact hc ha hb hd he hh
  have hV (t : unitInterval) : (t.val : ℂ) ∈ V := by
    change x + (t.val : ℂ) • (y - x) ∈ U
    rw [show (t.val : ℂ) = algebraMap ℝ ℂ t.val from rfl,IsScalarTower.algebraMap_smul]
    exact hc.add_smul_sub_mem hx hy t.prop
  let Z := {z | z ∈ V ∧ f (g z) = 0}
  have hZ : Z.Countable := count_zeros (f := f ∘ g) (fun z hz => (hf _ hz).comp (hg z))
    hv.isPreconnected (x := 0) (by change g 0 ∈ U; rwa [h₀]) (by rwa [comp_apply,h₀])
  have hh := avoid (ho.preimage hgc) hV hZ (fun h => hfx (h₀ ▸ h.2)) (fun h => hfy (h₁ ▸ h.2))
  rw [← h₀,← h₁]
  exact (hh.map hgc.continuousOn).mono (by rintro _ ⟨z,⟨hz,hn⟩,rfl⟩; exact ⟨hz,fun he => hn ⟨hz,he⟩⟩)

end cxConnect

end
end SharpPeriods.ApparentComplement
