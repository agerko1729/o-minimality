module

public import Speissegger.Subanalytic.Approx.Coordinate
public import Speissegger.Subanalytic.Cuts

@[expose] public section

/-! # Either every centre admits a comparable scale or some centre has a gap -/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v : X → ℝ}

structure Offset (K : Algebra p) (v : X → ℝ) where
  b : X → ℝ
  hb : K.mem b
  sign : ℝ
  sq : sign^2 = 1
  separated : Gap K (fun x => sign*(v x-b x))

def Offset.w (A : Offset K v) := fun x => A.sign * (v x - A.b x)

theorem Offset.gap (A : Offset K v) : Gap K A.w := A.separated

theorem Offset.recover (A : Offset K v) (x : X) : A.b x + A.sign * A.w x = v x := by
  rw [w,← mul_assoc,← pow_two,A.sq,one_mul]
  ring

theorem Cuts.alternatives (hc : Cuts K v) (hne : ∀ f, K.mem f → ¬ v =ᶠ[p.u] f) :
    Approximable K v ∨ Nonempty (Offset K v) := by
  classical
  by_cases h : Approximable K v
  · exact .inl h
  right
  unfold Approximable at h
  push Not at h
  obtain ⟨b,hb,hh⟩ := h
  have h₀ {g : X → ℝ} {a : ℝ} (hg : K.mem g) (hn : ∀ᶠ x in p.l, g x ≠ 0)
      (ht : Tendsto (fun x => (v x-b x) / g x) p.l (𝓝 a)) : a = 0 := by
    by_contra he
    exact hh g a hg hn he ht
  by_cases he : ∀ᶠ x in p.u, b x < v x
  · have hg : Gap K (v-b) := ⟨hc.shift hb,(hc.above hb he).mono fun _ h => sub_pos.mpr h,
      fun hf hn ht => h₀ hf hn ht⟩
    exact ⟨⟨b,hb,1,one_pow _,by simpa only [one_mul,Pi.sub_def] using hg⟩⟩
  have ht : ∀ᶠ x in p.u, v x < b x := by
    filter_upwards [Ultrafilter.eventually_not.mpr he,Ultrafilter.eventually_not.mpr (hne b hb)]
      with x hn he
    exact lt_of_le_of_ne (le_of_not_gt hn) he
  have hg : Gap K (-(v-b)) := by
    refine ⟨(hc.shift hb).neg,(hc.below hb ht).mono fun _ h => neg_pos.mpr (sub_neg.mpr h),?_⟩
    intro g t h₁ h₂ h₃
    have hs : Tendsto (fun x => (v x - b x)/g x) p.l (𝓝 (-t)) := by
      simpa only [Pi.neg_apply,Pi.sub_apply,neg_div,neg_neg] using h₃.neg
    exact neg_eq_zero.mp (h₀ h₁ h₂ hs)
  exact ⟨⟨b,hb,-1,by norm_num,by simpa only [neg_one_mul,Pi.neg_def,Pi.sub_def] using hg⟩⟩

end Speissegger.Subanalytic
