module

public import Speissegger.LimitQuestion
public import Speissegger.Frechet.Interval

/-! # Identification of a uniform limit with a given Hausdorff limit -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.CompactPaths
open Question LimitQuestion

set_option autoImplicit false

variable {γ : ℕ → Path} {g : ℕ → ℝ → ℝ} {s t : ℕ → ℝ} {p : Path} {φ : ℕ → ℕ}
    (hg : ∀ k, Frechet.Change (g k) 0 1 (s k) (t k))
    (hl : TendstoUniformlyOn (fun k => γ (φ k) ∘ g (φ k)) p atTop I)
include hg hl

theorem loop (he : ∀ k, γ k (s k) = γ k (t k)) : p 0 = p 1 := by
  have h₀ := hl.tendsto_at (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩)
  have h₁ := hl.tendsto_at (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩)
  have hh (k : ℕ) : (γ (φ k) ∘ g (φ k)) 0 = (γ (φ k) ∘ g (φ k)) 1 := by
    simp only [Function.comp_apply,(hg _).start,(hg _).stop,he]
  exact tendsto_nhds_unique (h₀.congr' (Eventually.of_forall hh)) h₁

theorem image_eq (hφ : StrictMono φ) (hp : ContinuousOn p I) {F : Set Space}
    (hc : IsClosed F) (hF : ImagesTend (fun k => γ k '' Icc (s k) (t k)) F) :
    F = p '' I := by
  have hh (e : ℝ) (he : 0 < e) : ∃ (n : ℕ),
      (∀ u ∈ I, dist (p u) (γ n (g n u)) < e) ∧
      (∀ x ∈ γ n '' Icc (s n) (t n), ∃ y ∈ F, dist x y < e) ∧
      (∀ y ∈ F, ∃ x ∈ γ n '' Icc (s n) (t n), dist x y < e) := by
    have h := (Metric.tendstoUniformlyOn_iff.mp hl e he).and
      (hφ.tendsto_atTop.eventually (hF e he))
    obtain ⟨k,hk⟩ := h.exists
    exact ⟨φ k,hk⟩
  apply Subset.antisymm
  · intro x hx
    rw [← (isCompact_Icc.image_of_continuousOn hp).isClosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro e he
    obtain ⟨n,h,_,hv⟩ := hh (e/2) (half_pos he)
    obtain ⟨_,⟨u,hu,rfl⟩,hd⟩ := hv x hx
    obtain ⟨v,hv',rfl⟩ := (hg n).surj hu
    refine ⟨p v,mem_image_of_mem _ hv',?_⟩
    rw [dist_comm]
    linarith [dist_triangle (p v) (γ n (g n v)) x,h v hv']
  rintro _ ⟨u,hu,rfl⟩
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro e he
  obtain ⟨n,h,hv,_⟩ := hh (e/2) (half_pos he)
  obtain ⟨v,hv',hd⟩ := hv _ (mem_image_of_mem _ ((hg n).maps hu))
  exact ⟨v,hv',by linarith [dist_triangle (p u) (γ n (g n u)) v,h u hu]⟩

end Speissegger.CompactPaths
