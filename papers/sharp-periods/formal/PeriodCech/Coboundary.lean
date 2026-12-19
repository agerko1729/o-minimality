module

public import PeriodDiagram.Tangent

@[expose] public section

/-!
# Testing a total coboundary on tangent germs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN MeasureTheory Filter

variable {G : Diagram.Shape} {a k n N : ℕ} {B : Diagram.Bundle G (RealSpace a)}
  {F : Diagram.Coordinates B}

/-- The two forms differ by the total differential of θ.
The identity is only tested on tangent germs in the node.
Degree zero requires no primitive. -/
structure Cohomologous (t : RealSpace a) (k : ℕ) (ω η θ : Diagram.Forms F) : Prop where
  first : ω.Smooth t k
  second : η.Smooth t k
  primitive : 0 < k → θ.Smooth t k.pred
  identity : ∀ n j, n+G.level j = k → ∀ (g : RealSpace n → (B.fiber t).X j) x,
    ContDiffAt ℝ ⊤ ((F.place t j) ∘ g) x →
    (∀ i e, ContDiffAt ℝ ⊤ ((F.place t i) ∘ (B.map i j e t) ∘ g) x) →
    density ((F.place t j) ∘ g) (ω.field t n j) x -
      density ((F.place t j) ∘ g) (η.field t n j) x = θ.pull t n j g x

namespace Cohomologous

variable {t : RealSpace a} {ω η θ : Diagram.Forms F}
  {V : Set (RealSpace a)} (hf : F.Maps V N) (ht : t ∈ V)
  (h : Cohomologous t k ω η θ) {j : G.Node} (hn : n+G.level j = k)
  {σ : Simp ((B.fiber t).X j) n} (hσ : σ ∈ tame (F.place t j) n)

theorem analytic {l : ℕ} {X : Type} [TopologicalSpace X] (f : C(X,RealSpace l))
    {s : Simp X n} (hs : s ∈ tame f n) :
    ∀ᵐ x ∂(volume.restrict (simplex n)), ContDiffAt ℝ ⊤ (f ∘ sample s) x := by
  obtain ⟨_,hd⟩ := hs
  filter_upwards [ae_restrict_of_ae (analytic_ae hd),ae_restrict_mem (compact_simplex n).isClosed.measurableSet]
    with x hx hm
  exact hx hm

include hf ht h hn hσ in
theorem almost : ∀ᵐ x ∂(volume.restrict (simplex n)),
    density ((F.place t j) ∘ sample σ) (ω.field t n j) x -
      density ((F.place t j) ∘ sample σ) (η.field t n j) x = θ.pull t n j (sample σ) x := by
  have hi : ∀ᵐ x ∂(volume.restrict (simplex n)),
      ∀ i e, ContDiffAt ℝ ⊤ ((F.place t i) ∘ (B.map i j e t) ∘ sample σ) x :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun e => analytic _ (hf.tame ht e hσ)
  filter_upwards [analytic (F.place t j) hσ,hi] with x hx he
  exact h.identity n j hn _ _ hx he

include hn hσ in
theorem density_integrable (hw : ω.Smooth t k) :
    IntegrableOn (density ((F.place t j) ∘ sample σ) (ω.field t n j)) (simplex n) := by
  obtain ⟨_,hd⟩ := hσ
  refine simplex_integrable hd (sample_continuous ((F.place t j).comp σ)) ?_
  rintro _ ⟨x,_,rfl⟩
  exact (hw n j hn _).continuousAt.continuousWithinAt

end Cohomologous
end SharpPeriods.Cech
