module

public import Speissegger.Frechet.Interval

/-! # Joining paths with a uniform speed bound -/

@[expose] public section
noncomputable section
open Set Speissegger.Frechet
namespace Speissegger.CompactPaths

set_option autoImplicit false

abbrev half : ℝ := 1/2

variable {E : Type} {p q : ℝ → E} {s t u : ℝ}

def splice (p q : ℝ → E) (x : ℝ) := if x ≤ half then p (2*x) else q (2*x-1)

theorem left (hx : s ≤ half) : splice p q s = p (2*s) := ite_eq_left hx

theorem right (he : p 1 = q 0) (hx : half ≤ s) : splice p q s = q (2*s-1) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [left le_rfl]
    norm_num [half,he]
  exact ite_eq_right h.not_ge

theorem first : Change (fun x => 2*x) 0 half 0 1 := by
  refine ⟨by norm_num [half],by fun_prop,fun _ _ _ _ h => ?_,by norm_num,by norm_num [half]⟩
  linarith

theorem second : Change (fun x => 2*x-1) half 1 0 1 := by
  refine ⟨by norm_num [half],by fun_prop,fun _ _ _ _ h => ?_,by norm_num [half],by norm_num⟩
  linarith

theorem joins {f g : ℝ → ℝ} (hf : Change f 0 1 s t) (hg : Change g 0 1 t u) :
    Change (splice f g) 0 1 s u := by
  have he := hf.stop.trans hg.start.symm
  have h := first.compose hf
  have k := second.compose hg
  have hl : EqOn (splice f g) (f ∘ fun x => 2*x) (Icc 0 half) := fun _ hx => left hx.2
  have hr : EqOn (splice f g) (g ∘ fun x => 2*x-1) (Icc half 1) := fun _ hx => right he hx.1
  have ha := first.lt.le
  have hb := second.lt.le
  refine ⟨zero_lt_one,?_,?_,(hl (left_mem_Icc.mpr ha)).trans h.start,
    (hr (right_mem_Icc.mpr hb)).trans k.stop⟩
  · rw [← Icc_union_Icc_eq_Icc ha hb]
    exact (h.cont.congr hl).union_of_isClosed (k.cont.congr hr) isClosed_Icc isClosed_Icc
  have h₁ : StrictMonoOn (splice f g) (Icc 0 half) :=
    fun x hx y hy hxy => by rw [hl hx,hl hy]; exact h.inc hx hy hxy
  have h₂ : StrictMonoOn (splice f g) (Icc half 1) :=
    fun x hx y hy hxy => by rw [hr hx,hr hy]; exact k.inc hx hy hxy
  intro x hx y hy hxy
  rcases le_or_gt y half with hh | hh
  · exact h₁ ⟨hx.1,hxy.le.trans hh⟩ ⟨hy.1,hh⟩ hxy
  rcases le_or_gt half x with hk | hk
  · exact h₂ ⟨hk,hx.2⟩ ⟨hh.le,hy.2⟩ hxy
  exact (h₁ ⟨hx.1,hk.le⟩ (right_mem_Icc.mpr ha) hk).trans
    (h₂ (left_mem_Icc.mpr hb) ⟨hh.le,hy.2⟩ hh)

theorem comp_splice (γ : ℝ → E) (f g : ℝ → ℝ) :
    γ ∘ splice f g = splice (γ ∘ f) (γ ∘ g) := by
  funext x
  by_cases h : x ≤ half <;> simp only [Function.comp_apply,splice,h,↓reduceIte]

variable [PseudoMetricSpace E] {K : ℝ}

def Pace (p : ℝ → E) (K : ℝ) :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → dist (p x) (p y) ≤ K*(y-x)

theorem Pace.splice (hp : Pace p K) (hq : Pace q K) (he : p 1 = q 0) : Pace (splice p q) (2*K) := by
  let f := CompactPaths.splice p q
  have h₁ (x y : ℝ) (hx : x ∈ Icc 0 half) (hy : y ∈ Icc 0 half) (hxy : x ≤ y) :
      dist (f x) (f y) ≤ (2*K)*(y-x) := by
    unfold f
    rw [left hx.2,left hy.2]
    exact (hp _ (first.maps hx) _ (first.maps hy) (first.inc.monotoneOn hx hy hxy)).trans_eq (by ring)
  have h₂ (x y : ℝ) (hx : x ∈ Icc half 1) (hy : y ∈ Icc half 1) (hxy : x ≤ y) :
      dist (f x) (f y) ≤ (2*K)*(y-x) := by
    unfold f
    rw [right he hx.1,right he hy.1]
    exact (hq _ (second.maps hx) _ (second.maps hy) (second.inc.monotoneOn hx hy hxy)).trans_eq (by ring)
  intro x hx y hy hxy
  change dist (f x) (f y) ≤ _
  rcases le_total y half with hh | hh
  · exact h₁ _ _ ⟨hx.1,hxy.trans hh⟩ ⟨hy.1,hh⟩ hxy
  rcases le_total half x with hk | hk
  · exact h₂ _ _ ⟨hk,hx.2⟩ ⟨hh,hy.2⟩ hxy
  have a := h₁ _ _ ⟨hx.1,hk⟩ (right_mem_Icc.mpr first.lt.le) hk
  have b := h₂ _ _ (left_mem_Icc.mpr second.lt.le) ⟨hh,hy.2⟩ hh
  exact ((dist_triangle _ _ _).trans (add_le_add a b)).trans_eq (by ring)

end Speissegger.CompactPaths
