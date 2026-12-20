module

public import PeriodRelativeBettiLocal

@[expose] public section

/-!
# A local section of the relative homology system through any class
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDiagram

open RelativeBetti

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  (F : Family S X) (k : ℕ)

def FlatCycles (U : Set S) (c : ∀ x, F.hom k x) : Prop :=
  ∀ {x y} (γ : Path x y), (∀ t, γ t ∈ U) → F.Travels k γ (c x) (c y)

theorem local_cycles (hF : Local.Stable F) (hS : Contracts S) (x : S) (b : F.hom k x) :
    ∃ (c : ∀ y, F.hom k y) (O : Set S), c x = b ∧ IsOpen O ∧ x ∈ O ∧ FlatCycles F k O c ∧
      ∀ s ∈ (F.rule k).atPoint x, ∀ᶠ y in 𝓝 x, s y (c y) = s x b := by
  obtain ⟨U,hx,_,hb⟩ := Local.basis F hF hS x univ univ_mem
  obtain ⟨O,hO,ho,hx'⟩ := mem_nhds_iff.mp (hS.joins x U (U.isOpen.mem_nhds hx))
  let P (y : S) (a : F.hom k y) := ∀ v : Cohomology (F.tube U) k, F.trace k U v x b = F.trace k U v y a
  have ex (y : S) (hy : y ∈ O) : ∃! a, P y a := by
    obtain ⟨γ,hγ⟩ := hO hy
    obtain ⟨a,ha,ea⟩ := Local.travels F k γ hF b
    refine ⟨a,fun v => F.trace_flat k U v γ hγ b a ha,fun d hd => ?_⟩
    obtain ⟨u,hu⟩ := Local.returns F k γ hF d
    have h : u = b := by
      apply Module.eval_apply_injective ℂ
      refine LinearMap.ext fun v => ?_
      obtain ⟨w,rfl⟩ := (hb k).2 v
      rw [← F.trace_at k hx w]
      exact (F.trace_flat k U w γ hγ u d hu).trans (hd w).symm
    exact ea d (h ▸ hu)
  let c (y : S) := if h : y ∈ O then (ex y h).choose else 0
  have hc (y : S) (hy : y ∈ O) : P y (c y) := by
    simp only [c,dite_eq_left hy]
    exact (ex y hy).choose_spec.1
  have ec : c x = b := (ex x hx').unique (hc x hx') (fun _ => rfl)
  have hU : O ⊆ U := fun _ h => (hO h).target_mem
  have hf : FlatCycles F k O c := by
    intro y z γ hγ
    have hy : y ∈ O := by simpa using hγ 0
    have hz : z ∈ O := by simpa using hγ 1
    obtain ⟨a,ha,_⟩ := Local.travels F k γ hF (c y)
    have he : a = c z := (ex z hz).unique
      (fun v => (hc y hy v).trans (F.trace_flat k U v γ (fun t => hU (hγ t)) _ _ ha)) (hc z hz)
    exact he ▸ ha
  refine ⟨c,O,ec,ho,hx',hf,?_⟩
  rintro s ⟨V,hV,hv⟩
  filter_upwards [hS.joins x (O ∩ V) (inter_mem (ho.mem_nhds hx') hV)] with y hy
  obtain ⟨γ,hγ⟩ := hy
  rw [← ec]
  exact (hv γ (fun t => (hγ t).2) _ _ (hf γ (fun t => (hγ t).1))).symm

end SharpPeriods.GeometricDiagram
