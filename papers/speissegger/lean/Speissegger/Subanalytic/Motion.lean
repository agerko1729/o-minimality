module

public import Speissegger.Subanalytic.Scene
public import Speissegger.Subanalytic.Separated
public import Speissegger.Terminal.Logarithmic

@[expose] public section

/-!
# Logarithmic motion at an order gap

The same separated coordinate may be dilated by any prepared
base function. Arguments of weight zero are centred by subtracting
their limits. Every other argument already has limit zero.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Subanalytic.Phase
open Prepare Terminal

variable {α : Type} {U : Generic α} {w : Point α → ℝ} (H : Gap (algebra U) w)
  (D : State U) {t : RealAt α} (ht : Factor U t)
  (he : ∀ᶠ x in U.tested, w x = t (project x) * D.z x)

include H ht he in
theorem dilate {c : Point α → ℝ} (hc : (algebra U).mem c) (q : ℚ) :
    ∃ g, Factor U g ∧ mon w c q =ᶠ[U.tested] (fun x => g (project x)*|D.z x|^(q:ℝ)) := by
  obtain ⟨f,hf,hc⟩ := hc
  refine ⟨_,hf.mul (ht.absPower q),?_⟩
  filter_upwards [H.pos,he,hc] with x hp he hc
  have hy : w x = |t (project x)| * |D.z x| := by rw [← abs_mul,← he,abs_of_pos hp]
  simp only [mon,hy,hc,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),Pi.mul_apply,
    Function.comp_apply,mul_assoc]

include H ht he in
theorem center {f : Point α → ℝ} {a : ℝ} (hf : Feature (algebra U) w f)
    (ha : Tendsto f U.tested (𝓝 a)) :
    ∃ (g : RealAt α) (q : ℚ), Factor U g ∧
      (fun x => f x-a) =ᶠ[U.tested] (fun x => g (project x)*|D.z x|^(q:ℝ)) := by
  obtain ⟨c,q,hc,rfl⟩ := hf
  obtain ⟨g,hg,hk⟩ := dilate H D ht he hc q
  by_cases hq : q = 0
  · subst q
    refine ⟨_,0,hg.sub (Factor.const U a),?_⟩
    filter_upwards [hk] with x hx
    simp only [hx,Pi.sub_apply,Rat.cast_zero,Real.rpow_zero,mul_one]
  have hz := (H.finite_weight hc hq (ha.mono_left U.tested_le)).2
  subst a
  exact ⟨g,q,hg,by simpa only [sub_zero] using hk⟩

variable {S : Scalar.System} {U : Generic S.Index} {w : Point S.Index → ℝ}

theorem motion (h : Regular S U) (A : Gap (algebra U) w) (D : State U)
    {r : RealAt S.Index} (hr : Factor U r)
    (he : ∀ᶠ x in U.tested, w x = r (project x) * D.z x)
    {v : Point S.Index → ℝ} (hv : Graded A v)
    (hm : ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) = v x * (S.V x.1 x.2).1)
    (old : S.Index → ℝ) :
    Scalar.covered S U ∨ ∃ C : Clock U, C.nearer old ∧
      ∃ q : ℚ, q ≠ 0 ∧ Tendsto (logarithmicSlope S D C) U.tested (𝓝 (q:ℝ)) := by
  classical
  obtain ⟨k,c,u,a,hc,⟨P⟩,ha,hu⟩ := hv
  obtain ⟨G,hG,hG'⟩ := dilate A D hr he hc k
  choose g q hg hg' using fun i => center A D hr he (P.controlled i)
    (tendsto_pi_nhds.mp P.limit i)
  have ht (i) : Tendsto (fun x => g i (project x)*|D.z x|^(q i:ℝ)) U.tested (𝓝 0) := by
    have hi := (tendsto_pi_nhds.mp P.limit i).sub_const (P.p i)
    rw [sub_self] at hi
    exact hi.congr' (hg' i)
  let F := fun y : ℝ × (P.I → ℝ) => P.read (P.p + y.2)
  have hF : AnalyticAt ℝ F (0,0) :=
    P.analytic.comp_of_eq (analyticAt_const.add analyticAt_snd) (add_zero _)
  have hn : F (0,0) ≠ 0 := by simpa only [F,add_zero,P.at_point] using ha
  have hs : ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) = G (project x)*|D.z x|^(k:ℝ) *
      F (0,fun i => g i (project x)*|D.z x|^(q i:ℝ)) * (S.V x.1 x.2).1 := by
    filter_upwards [hm,hu,hG',P.equal,eventually_all.mpr hg'] with x h₁ h₂ h₃ h₄ h₅
    have hh : P.p + (fun i => g i (project x)*|D.z x|^(q i:ℝ)) = P.x x := by
      funext i
      simp only [Pi.add_apply,← h₅ i,add_sub_cancel]
    rw [h₁,h₂,Pi.mul_apply,h₃,h₄]
    simp only [F,hh]
  rcases h.logarithmic D (Bounded.const U 0) hG k hg q ht hF hn hs old with h | ⟨_,h⟩
  · exact .inl h
  exact .inr h

end Speissegger.Subanalytic.Phase
