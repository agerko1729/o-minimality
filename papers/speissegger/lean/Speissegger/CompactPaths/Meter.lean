module

public import Speissegger.CompactPaths.Subdivision
public import Speissegger.CompactPaths.Join

/-! # A linear change of parameter on pieces monotone in every coordinate -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.CompactPaths
open Question

set_option autoImplicit false

def length (p q : Space) := |p.1.1-q.1.1| + |p.1.2-q.1.2| + |p.2-q.2|

lemma dist_le_length (p q : Space) : dist p q ≤ length p q := by
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff,length]
  have h₁ := abs_nonneg (p.1.1-q.1.1)
  have h₂ := abs_nonneg (p.1.2-q.1.2)
  have h₃ := abs_nonneg (p.2-q.2)
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

lemma coordinate_bounds {p : Space} (h : p ∈ sphere) :
    |p.1.1| ≤ 1 ∧ |p.1.2| ≤ 1 ∧ |p.2| ≤ 1 := by
  change p.1.1*p.1.1+p.1.2*p.1.2+p.2*p.2=1 at h
  have a := sq_nonneg p.1.1
  have b := sq_nonneg p.1.2
  have c := sq_nonneg p.2
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith

lemma length_le {p q : Space} (hp : p ∈ sphere) (hq : q ∈ sphere) : length p q ≤ 6 := by
  obtain ⟨h₁,h₂,h₃⟩ := coordinate_bounds hp
  obtain ⟨k₁,k₂,k₃⟩ := coordinate_bounds hq
  unfold length
  linarith [abs_sub p.1.1 q.1.1,abs_sub p.1.2 q.1.2,abs_sub p.2 q.2]

variable {a b : ℝ} {γ : Path}

lemma OneWay.sign {f : ℝ → ℝ} (h : OneWay f a b) :
    ∃ c : ℝ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → c*f y-c*f x = |f x-f y| := by
  rcases h with h | h
  · refine ⟨1,fun x hx y hy hxy => ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (h hx hy hxy))]
    ring
  refine ⟨-1,fun x hx y hy hxy => ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (h hx hy hxy))]
  ring

def meter (γ : Path) (c : Space) (x : ℝ) := x + dot c (γ x)

theorem Straight.meter (h : Straight γ a b) :
    ∃ c, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      meter γ c y - meter γ c x = y-x+length (γ x) (γ y) := by
  obtain ⟨u,hu⟩ := h.1.sign
  obtain ⟨v,hv⟩ := h.2.1.sign
  obtain ⟨w,hw⟩ := h.2.2.sign
  refine ⟨((u,v),w),fun x hx y hy hxy => ?_⟩
  have ha : u * (γ y).1.1 - u * (γ x).1.1 = |(γ x).1.1 - (γ y).1.1| := hu x hx y hy hxy
  have hb : v * (γ y).1.2 - v * (γ x).1.2 = |(γ x).1.2 - (γ y).1.2| := hv x hx y hy hxy
  have hc : w * (γ y).2 - w * (γ x).2 = |(γ x).2 - (γ y).2| := hw x hx y hy hxy
  dsimp [CompactPaths.meter,dot,length]
  linarith only [ha,hb,hc]

open Frechet in
theorem Straight.stretch (h : Straight γ a b) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : ContinuousOn γ (Icc a b)) (hr : MapsTo γ (Icc a b) sphere) :
    ∃ (c : Space) (d r : ℝ) (g : ℝ → ℝ), Change g 0 1 a b ∧ Pace (γ ∘ g) 7 ∧
      ∀ x ∈ CompactPaths.I, ∀ t ∈ Icc a b, g x = t ↔ t + dot c (γ t) = d+x*r := by
  obtain ⟨c,he⟩ := h.meter
  let m := CompactPaths.meter γ c
  have hm : ContinuousOn m (Icc a b) := by
    exact continuousOn_id.add (((continuousOn_const.mul hc.fst.fst).add
      (continuousOn_const.mul hc.fst.snd)).add (continuousOn_const.mul hc.snd))
  have hi : StrictMonoOn m (Icc a b) := by
    intro x hx y hy hxy
    have hh := he x hx y hy hxy.le
    have hpos : 0 ≤ length (γ x) (γ y) := dist_nonneg.trans (dist_le_length _ _)
    unfold m
    linarith
  have h₀ := left_mem_Icc.mpr hab.le
  have h₁ := right_mem_Icc.mpr hab.le
  have huv : m a < m b := hi h₀ h₁ hab
  have hsize : m b - m a ≤ 7 := by
    change CompactPaths.meter γ c b - CompactPaths.meter γ c a ≤ 7
    rw [he a h₀ b h₁ hab.le]
    linarith [length_le (hr h₀) (hr h₁)]
  have hlin := change_linear huv
  obtain ⟨f,hf,_,hf'⟩ := (show Change m a b (m a) (m b) from ⟨hab,hm,hi,rfl,rfl⟩).inverse
  let g := f ∘ linear (m a) (m b)
  have hg : Change g 0 1 a b := hlin.compose hf
  have hl {x} (hx : x ∈ CompactPaths.I) : m (g x) = m a + x * (m b - m a) := hf' _ (hlin.maps hx)
  refine ⟨c,m a,m b-m a,g,hg,?_,?_⟩
  · intro x hx y hy hxy
    have hlt := hg.inc.monotoneOn hx hy hxy
    have heq : m (g y) - m (g x) = g y-g x+length (γ (g x)) (γ (g y)) :=
      he _ (hg.maps hx) _ (hg.maps hy) hlt
    rw [hl hx,hl hy] at heq
    refine (dist_le_length (γ (g x)) (γ (g y))).trans ?_
    nlinarith only [heq,hlt,mul_le_mul_of_nonneg_right hsize (sub_nonneg.mpr hxy)]
  intro x hx t ht
  exact ⟨fun e => e ▸ hl hx,fun e => hi.injOn (hg.maps hx) ht ((hl hx).trans e.symm)⟩

end Speissegger.CompactPaths
