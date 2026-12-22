module

public import Speissegger.COne.Agree

@[expose] public section

/-!
# Holonomy inside one analytic patch

Adapted from Hilbert16.Assembly.Link (0BSD).
-/

noncomputable section
open Set Filter Topology Function Dulac Hilbert16 Hilbert16.Holonomy

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane} {x y : Plane}

theorem linkAt {U : Set Plane} (B : Box V x) (D : Box V y) (ha : AnalyticOnNhd ℝ V U) (hn : V y ≠ 0)
    (ho : IsOpen U) (hu : Surface.Runs V U x y) : Nonempty (Link B D U) := by
  obtain ⟨T,γ,hT,h₀,hy,hγ⟩ := hu
  have hx : x ∈ U := h₀ ▸ (hγ _ (left_mem_Icc.mpr hT.le)).2
  have hy' : y ∈ U := hy ▸ (hγ _ (right_mem_Icc.mpr hT.le)).2
  obtain ⟨A,hA⟩ := DulacOmin.Tangency.arcAt hT.le (fun t ht => ha _ (hγ t ht).2) h₀ (fun t ht => (hγ t ht).1)
  obtain ⟨H,τ,hH,hτ,hHa,hτa,he⟩ := A.hit hT ((hA _ (right_mem_Icc.mpr hT.le)).trans hy) hn
  have hB : ∀ᶠ q in 𝓝 (0:Plane), A.flow q = B.flow q := by
    have h := agreeAt A B (ha x hx) (H := id) (τ := fun _ => 0) continuousAt_id continuousAt_const rfl
      (left_mem_Icc.mpr hT.le) (A.run.mono fun _ h => h.1)
    simpa using h
  have hD := agreeAt A D (ha y hy') hHa.continuousAt hτa.continuousAt hH
    (hτ.symm ▸ right_mem_Icc.mpr hT.le) (he.mono fun _ h => h.2)
  let r := fun p : Plane × Plane => B.ξ p.1
  let u := fun p : Plane × Plane => (B.coord p.1).2
  let w := fun p : Plane × Plane => (D.coord p.2).2
  let v := fun p => w p + τ (r p)
  let p₀ := (x,y)
  have hr : r p₀ = 0 := B.ξ₀
  have hu₀ : u p₀ = 0 := congrArg Prod.snd B.zero
  have hw₀ : w p₀ = 0 := congrArg Prod.snd D.zero
  have hv₀ : v p₀ = T := by simp [v,hw₀,hr,hτ]
  have cr : ContinuousAt r p₀ := B.analyticξ.continuousAt.comp_of_eq continuousAt_fst rfl
  have cu : ContinuousAt u p₀ := B.analytic.continuousAt.snd.comp_of_eq continuousAt_fst rfl
  have cw : ContinuousAt w p₀ := D.analytic.continuousAt.snd.comp_of_eq continuousAt_snd rfl
  have cv : ContinuousAt v p₀ := cw.add (hτa.continuousAt.comp_of_eq cr hr)
  have hpos := cu.eventually_lt cv (by rw [hu₀,hv₀]; exact hT)
  have hin : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (u p) (v p),
      t ∈ Ioo (-A.δ) (T+A.δ) ∧ A.flow (r p,t) ∈ U := by
    let F := fun q : (Plane × Plane) × ℝ => (r q.1,u q.1+q.2*(v q.1-u q.1))
    have hh : ∀ᶠ p in 𝓝 p₀, ∀ b ∈ Icc (0:ℝ) 1,
        (F (p,b)).2 ∈ Ioo (-A.δ) (T+A.δ) ∧ A.flow (F (p,b)) ∈ U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro b hb
      have ht : b*T ∈ Icc 0 T := ⟨mul_nonneg hb.1 hT.le,mul_le_of_le_one_left hT.le hb.2⟩
      have hc : ContinuousAt F (p₀,b) :=
        (cr.comp_of_eq continuousAt_fst rfl).prodMk ((cu.comp_of_eq continuousAt_fst rfl).add
          (continuousAt_snd.mul ((cv.sub cu).comp_of_eq continuousAt_fst rfl)))
      have hF : F (p₀,b) = (0,b*T) := by simp [F,hr,hu₀,hv₀]
      have hm := (A.analytic ht).continuousAt (ho.mem_nhds ((hA _ ht).symm ▸ (hγ _ ht).2))
      have hm' : ∀ᶠ q in 𝓝 ((0:ℝ),b*T), q.2 ∈ Ioo (-A.δ) (T+A.δ) :=
        continuousAt_snd (isOpen_Ioo.mem_nhds (A.interval ht))
      exact (show Tendsto F (𝓝 (p₀,b)) (𝓝 (0,b*T)) from hF ▸ hc.tendsto).eventually
        (hm'.and hm)
    filter_upwards [hh,hpos] with p hp hp' t ht
    have hp'' : 0 < v p-u p := sub_pos.mpr hp'
    have hm := hp ((t-u p)/(v p-u p)) ⟨div_nonneg (sub_nonneg.mpr ht.1) hp''.le,
      (div_le_one hp'').mpr (sub_le_sub_right ht.2 _)⟩
    simpa [F,div_mul_cancel₀ _ hp''.ne'] using hm
  have hb : Tendsto (fun p : Plane × Plane => B.coord p.1) (𝓝 p₀) (𝓝 0) :=
    (B.zero ▸ B.analytic.continuousAt.tendsto).comp continuousAt_fst
  have hd : Tendsto (fun p => (r p,w p)) (𝓝 p₀) (𝓝 (0:Plane)) := by
    have hh := (cr.prodMk cw).tendsto
    simpa [hr,hw₀,show ((0,0):Plane) = 0 from rfl] using hh
  refine ⟨⟨H,A.flow,τ,hHa,hH,he,?_⟩⟩
  filter_upwards [hpos,hin,hb.eventually hB,hd.eventually hD,(hr ▸ cr.tendsto).eventually A.run,
    continuousAt_fst.tendsto.eventually B.right,continuousAt_snd.tendsto.eventually D.right]
    with p hp hm h₁ h₂ h₃ h₄ h₅ heq
  refine ⟨v p-u p,(fun t => A.flow (r p,t+u p)),sub_pos.mpr hp,?_,?_,?_⟩
  · simp only [zero_add]
    exact h₁.trans h₄
  · simp only [sub_add_cancel]
    have hh : (H (r p),w p) = D.coord p.2 := Prod.ext heq rfl
    exact h₂.trans ((congrArg D.flow hh).trans h₅)
  intro t ht
  obtain ⟨ht',ht''⟩ := hm (t+u p) (by constructor <;> linarith [ht.1,ht.2])
  have hsol := ((h₃.2 _ ht').2.scomp t ((hasDerivAt_id' t).add_const (u p)))
  exact ⟨hsol.congr_deriv (one_smul _ _),ht''⟩

end Speissegger.COne
