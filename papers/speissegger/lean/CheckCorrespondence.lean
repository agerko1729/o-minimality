module

public import Speissegger.Correspondence.Formulas
public import Speissegger.Correspondence.Family

/-! # Independent input and language checks for the spherical statement -/

noncomputable section
open Set Filter Topology Dulac Speissegger.Sphere DulacOmin FirstOrder.Language.Structure
set_option autoImplicit false

namespace Independent

/-- The input contains no endpoint codes, admissible atoms,
definability of the trajectory, graph equations or finiteness
postulates. The open time interval may be infinite on either side. -/
example (X : Space → Space) (W : Set Space) (C : Set (Set Space))
    (htan : ∀ p ∈ globe, dot p (X p) = 0)
    (ha : ∀ p ∈ globe, ∃ n ∈ globe, p ∈ visible n ∧
      AnalyticAt ℝ (chartField n X) (read n p))
    (hw : Formulas.Region W) (hW : W ⊆ globe) (hC : C.Finite)
    (hc : ∀ H ∈ C, H ⊆ globe ∧ Formulas.Region H ∧
      (Nonempty ((ℝ × ℝ) ≃ₜ H) ∨ Nonempty (ℝ ≃ₜ H)))
    (hd : ∀ H ∈ C, Disjoint W H)
    (f : ℝ → ℝ) (ξ η : ℝ → Space) (hξ : AnalyticAt ℝ ξ 0) (hη : AnalyticAt ℝ η 0)
    (δ : ℝ) (hδ : 0 < δ) (hinj : InjOn η (Ioo 0 δ)) (hf : Tendsto f (𝓝[>] 0) (𝓝[>] 0))
    (h : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ξ u ∈ W ∧ η (f u) ∈ W ∧ ξ u ≠ η (f u) ∧ X (ξ u) ≠ 0 ∧ X (η (f u)) ≠ 0 ∧
      ∃ H ∈ C, ∃ (s t : Option ℝ) (γ : ℝ → Space),
        (s.elim univ Ioi ∩ t.elim univ Iio).Nonempty ∧
        (∀ v ∈ s.elim univ Ioi ∩ t.elim univ Iio,
          HasDerivAt γ (X (γ v)) v ∧ X (γ v) ≠ 0 ∧ γ v ∈ H) ∧
        Tendsto γ (s.elim atBot fun z => 𝓝[>] z) (𝓝 (ξ u)) ∧
        Tendsto γ (t.elim atTop fun z => 𝓝[<] z) (𝓝 (η (f u)))) :
    f ∈ Formulas.germs := by
  refine ⟨X,W,C,ξ,η,δ,⟨htan,ha⟩,⟨hw,hW,hC,hc,hd⟩,hξ,hη,hδ,hinj,hf,?_⟩
  filter_upwards [h] with u hu
  obtain ⟨hx,hy,hne,hx',hy',H,hH,s,t,γ,hn,hg,hs,ht⟩ := hu
  refine ⟨hx,hy,hne,H,hH,hW hx,hW hy,hx',hy',s,t,γ,hn,?_,hs,ht⟩
  exact fun v hv => ⟨(hg v hv).1,(hg v hv).2.1,(hg v hv).2.2,(hc H hH).1 (hg v hv).2.2⟩

/-- Every short germ graph occurs literally as a binary predicate.
All formulas and parameter sets in the common language are allowed. -/
example :
    ∃ d : Formulas.germs → ℝ, (∀ f, 0 < d f) ∧
      let L := Formulas.language d
      (∀ f : Formulas.germs, ∃ R : L.Relations 2, ∀ x : Fin 2 → ℝ, RelMap R x ↔
        0 < x 0 ∧ x 0 < d f / 2 ∧ f.val (x 0) = x 1) ∧
      (∀ A S : Set ℝ, A.Definable₁ L S →
        ∃ n : ℕ, ∃ p : Fin n → Wilkie.UnaryPiece, S = ⋃ i, (p i).carrier) := by
  obtain ⟨d,hd,hm,_,hg⟩ := Formulas.speissegger
  exact ⟨d,hd,hg,hm⟩

/-- The default site is the ambient origin. It is distinct from
the omitted point and every other point of the sphere. -/
example (X : Space → Space) (W : Set Space) (C : Set (Set Space))
    (h : Formulas.Sections W C) (ha : AnalyticField X) (p q : Space) (hq : q ∈ globe) :
    forward X W C p = q ↔ p ∈ W ∧ q ∈ W ∧ p ≠ q ∧ ∃ H ∈ C, Passage X H p q := by
  constructor
  · intro he
    by_cases hp : ∃ y, (p,y) ∈ successors X W C
    · obtain ⟨y,hy⟩ := hp
      have hqy := he.symm.trans (h.definable.forward_eq ha hy)
      rw [hqy]
      exact hy
    rw [forward_default hp] at he
    rw [← he] at hq
    simp [globe,dot] at hq
  exact fun hh => h.definable.forward_eq ha hh

end Independent

#print axioms Speissegger.Descent.regular
#print axioms Speissegger.Sphere.intrinsic_cells
#print axioms Speissegger.Sphere.graph_edges
#print axioms Speissegger.Sphere.FamilySections.progression
#print axioms Speissegger.Sphere.correspondence_maps
#print axioms Speissegger.Sphere.correspondence_language
#print axioms Speissegger.Sphere.Formulas.speissegger
