module

public import Speissegger.Subanalytic.Scales
public import Speissegger.Subanalytic.Trace

@[expose] public section

/-! # Reducing a profile to two small arguments with base product -/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {w f : X → ℝ}

theorem Profiled.graded {a : ℝ} (hf : Profiled K w f a) (h : Gap K w) : Graded h f := by
  classical
  obtain ⟨D⟩ := hf
  choose c q hc he using D.controlled
  have ht (i) : Tendsto (mon w (c i) (q i)) p.l (𝓝 (D.p i)) :=
    he i ▸ tendsto_pi_nhds.mp D.limit i
  obtain ⟨s,hs,k,hk⟩ := Profiles.common_step q
  have hn := hs.ne'
  have hk' := fun i => (hk i).1
  obtain ⟨d,hd,hd',g,j,hg,hg',hg''⟩ := h.collect hc ht hk' hn
  obtain ⟨d',he₀,he',g',j',hl,hl',hl''⟩ := h.collect hc ht hk' (neg_ne_zero.mpr hn)
  let b := fun x i => if q i = 0 then c i x else if 0 < q i then g x i else g' x i
  let l := fun i => if q i = 0 then D.p i else if 0 < q i then j i else j' i
  have hb (i) : K.mem (fun x => b x i) ∧ Tendsto (fun x => b x i) p.l (𝓝 (l i)) := by
    by_cases h₀ : q i = 0
    · have hh : Tendsto (c i) p.l (𝓝 (D.p i)) := by simpa only [h₀,mon_zero] using ht i
      simpa only [b,l,ite_eq_left h₀] using And.intro (hc i) hh
    by_cases hp : 0 < q i
    · simpa only [b,l,ite_eq_right h₀,ite_eq_left hp] using
        And.intro (K.component hg i) (tendsto_pi_nhds.mp hg' i)
    simpa only [b,l,ite_eq_right h₀,ite_eq_right hp] using
      And.intro (K.component hl i) (tendsto_pi_nhds.mp hl' i)
  have hm := K.maps_pi (f := b) fun i => (hb i).1
  have hm' := tendsto_pi_nhds.mpr (fun i => (hb i).2)
  let E := D.I → ℝ
  let F := fun (v : E × (ℝ × ℝ)) i => if q i = 0 then v.1 i
    else if 0 < q i then v.1 i * v.2.1^k i else v.1 i * v.2.2^k i
  have hF : AnalyticAt ℝ F (l,(0,0)) := by
    refine AnalyticAt.pi fun i => ?_
    have hh : AnalyticAt ℝ (fun v : E × (ℝ × ℝ) => v.1 i) (l,(0,0)) :=
      ((ContinuousLinearMap.proj i : E →L[ℝ] ℝ).analyticAt l).comp_of_eq analyticAt_fst rfl
    split_ifs
    · exact hh
    · exact hh.mul ((analyticAt_fst.comp analyticAt_snd).pow _)
    exact hh.mul ((analyticAt_snd.comp analyticAt_snd).pow _)
  let z := mon w d s
  let v := mon w d' (-s)
  let y := fun x => (b x,(z x,v x))
  have hy : Tendsto y p.l (𝓝 (l,(0,0))) := hm'.prodMk_nhds (hd'.prodMk_nhds he')
  have hi (i) : (fun x => F (y x) i) =ᶠ[p.l] fun x => D.x x i := by
    rw [he i]
    by_cases h₀ : q i = 0
    · simp only [F,y,b,h₀,↓reduceIte,mon_zero]
      exact .rfl
    have hh := (hk i).2 h₀
    by_cases hp : 0 < q i
    · rw [abs_of_pos (Rat.cast_pos.mpr hp)] at hh
      simpa only [F,y,b,ite_eq_right h₀,ite_eq_left hp] using hg'' i hh
    have hneg : (q i:ℝ) = (-s:ℚ) * (k i:ℝ) := by
      have hk₀ : (q i:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
      rw [abs_of_nonpos hk₀] at hh
      rw [Rat.cast_neg,neg_mul,← hh,neg_neg]
    simpa only [F,y,b,ite_eq_right h₀,ite_eq_right hp] using hl'' i hneg
  have hY : F ∘ y =ᶠ[p.l] D.x := (eventually_all.mpr hi).mono fun x hh => funext hh
  have hP := tendsto_nhds_unique ((hF.continuousAt.tendsto.comp hy).congr' hY) D.limit
  have heq : z * v =ᶠ[p.l] d * d' := by
    simpa only [add_neg_cancel,mon_zero] using
      h.mon_mul (f := d) (g := d') (r := s) (s := -s)
  have H := h.two_variable hm hm' (Carries.mono h hd s) (Carries.mono h he₀ (-s))
    hn (neg_ne_zero.mpr hn) (ne_of_gt (lt_trans (neg_neg_of_pos hs) hs)) hd' he'
    (K.mul hd he₀) heq (D.analytic.comp_of_eq hF hP)
  refine H.congr ?_
  filter_upwards [hY,D.equal] with x hy hx
  exact (congrArg D.read hy).trans hx.symm

end Speissegger.Subanalytic
