module

public import Speissegger.SurfaceQuestion
public import Speissegger.CycleAnswer.Arcs
public import Speissegger.COne.SphereCuts

/-! # Removing the auxiliary zero extension of the velocity -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.SurfaceQuestion
open Question FamilyQuestion

set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma domain_iff {V : A × E → E} {D : Set (A × E)} {M H : Set E}
    {η : ℝ → E} {a : A} {T : ℝ} :
    Segment (fun z => V (a,z)) H (M ∩ fibre D a) η T ↔
      Segment (fun z => D.indicator V (a,z)) H M η T := by
  constructor
  · rintro ⟨ht,hd,hn,hi,hs⟩
    have he t (h : t ∈ Icc 0 T) : D.indicator V (a,η t) = V (a,η t) :=
      indicator_of_mem (show (a,η t) ∈ D from (hs t h).2) V
    exact ⟨ht,fun t h => (hd t h).congr_deriv (he t h).symm,
      fun t h => (he t h).trans_ne (hn t h),hi,fun t h => (hs t h).1⟩
  rintro ⟨ht,hd,hn,hi,hs⟩
  have hu t (h : t ∈ Icc 0 T) : (a,η t) ∈ D := by
    by_contra hm
    exact hn t h (indicator_of_notMem hm V)
  have he t (h : t ∈ Icc 0 T) : D.indicator V (a,η t) = V (a,η t) := indicator_of_mem (hu t h) _
  exact ⟨ht,fun t h => (hd t h).congr_deriv (he t h),
    fun t h => (he t h).symm.trans_ne (hn t h),hi,fun t h => ⟨hs t h,hu t h⟩⟩

theorem plane_graph (V : A × Plane → Plane) (D : Set (A × Plane)) (γ : ℝ → Plane)
    (B : Set A) (δ : ℝ) (Y : Set (A × Plane)) :
    passages V D univ distance γ B δ Y =
      Frechet.cut Frechet.Gauge.euclidean (D.indicator V) γ B δ Y := by
  rw [← FamilyQuestion.transition_graph]
  ext w
  constructor
  · rintro ⟨hB,⟨h₀,h₁⟩,T,η,h,hx,hy,hf⟩
    exact ⟨hB,h₀,h₁,T,η,domain_iff.mp h,hx,hy,hf⟩
  rintro ⟨hB,h₀,h₁,T,η,h,hx,hy,hf⟩
  exact ⟨hB,⟨h₀,h₁⟩,T,η,domain_iff.mpr h,hx,hy,hf⟩

theorem sphere_graph (V : A × Space → Space) (D : Set (A × Space)) (γ : ℝ → Space)
    (B : Set A) (δ : ℝ) (Y : Set (A × Space)) :
    passages V D sphere CycleQuestion.chord γ B δ Y =
      SphereCycles.cut SphereCycles.Gauge.chordal (D.indicator V) γ B δ Y := by
  ext w
  constructor
  · rintro ⟨hB,hu,T,η,h,hx,hy,hf⟩
    obtain ⟨ht,hd,hn,hi,hc⟩ := domain_iff.mp h
    exact ⟨hB,hu,T,η,⟨ht,hd,hn,fun _ _ => mem_univ _,hc⟩,hx,hy,hi,
      (CycleQuestion.sphere_follows ..).mp hf⟩
  rintro ⟨hB,hu,T,η,⟨ht,hd,hn,_,hc⟩,hx,hy,hi,hf⟩
  exact ⟨hB,hu,T,η,domain_iff.mpr ⟨ht,hd,hn,hi,hc⟩,hx,hy,
    (CycleQuestion.sphere_follows ..).mpr hf⟩

end Speissegger.SurfaceQuestion
