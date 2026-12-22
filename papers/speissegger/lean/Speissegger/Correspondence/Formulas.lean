module

public import Speissegger.Correspondence

/-!
# A language specified by the fields and the passages

In the input language all spherical fields and their stereographic
velocities have graph predicates. In addition the ordered real field
has all restricted analytic functions and the exponential. A section
or cell can be given by any formula with real parameters, directly
or in a stereographic plane. The larger language adds every forward
progression and all the correspondence germs. Neither language is
specified by reference to admissible atoms or any finiteness theorem.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16.Interior.Bridge DulacOmin FirstOrder.Language.Structure
namespace Speissegger.Sphere.Formulas

def fields : Named.Predicates := fun k =>
  {S | ∃ X : Space → Space, AnalyticField X ∧
    ((∃ e : (Fin k → ℝ) →L[ℝ] Pair, S = e ⁻¹' graphOn globe X) ∨
     ∃ n ∈ globe, ∃ e : (Fin k → ℝ) →L[ℝ] (Plane × Plane),
       S = e ⁻¹' graphOn univ (chartField n X))}

abbrev input := Named.language (∅ : Set (ℝ → ℝ)) (fun _ => 1) true fields

lemma fields_interpreted (k : ℕ) : fields k ⊆ Named.allRelations sourceAtoms k := by
  rintro _ ⟨X,h,⟨e,rfl⟩ | ⟨n,hn,e,rfl⟩⟩
  · exact h.definable.graph.pull e
  exact (h.chart_definable hn).graph.pull e

theorem interpreted : Interprets sourceAtoms input :=
  Named.interprets (fun f => f.property.elim) fields_interpreted

def described {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Set E) : Prop :=
  ∃ (k : ℕ) (S : Set (Fin k → ℝ)) (e : (Fin k → ℝ) →L[ℝ] E),
    (univ : Set ℝ).Definable input S ∧ H = e '' S

lemma described.definable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Set E} (h : described H) : Definable sourceAtoms H := by
  obtain ⟨k,S,e,h,rfl⟩ := h
  exact (interpreted.definable h).image e

inductive Region : Set Space → Prop
  | ambient {H} : described H → Region H
  | chart {H} {n : Space} : n ∈ globe → described H → Region (paint n '' H)
  | point (p : Space) : Region {p}
  | empty : Region ∅
  | union {H K} : Region H → Region K → Region (H ∪ K)

lemma Region.definable {H : Set Space} (h : Region H) : Definable sourceAtoms H := by
  induction h with
  | ambient h => exact h.definable
  | chart _ h =>
    exact ((paint_definable (DefMap.const _) DefMap.var).restrict h.definable (subset_univ _)).image
  | point p =>
    have h := ((DefMap.var (T := sourceAtoms) (X := Space)).sub (DefMap.const p)).test .origin
    simpa only [id_eq,mem_singleton_iff,sub_eq_zero,ofPred_eq_eq_singleton] using h
  | empty => exact .empty
  | union _ _ ha hb => exact ha.union hb

structure Sections (W : Set Space) (C : Set (Set Space)) : Prop where
  gates : Region W
  sphere : W ⊆ globe
  finite : C.Finite
  cells : ∀ H ∈ C, H ⊆ globe ∧ Region H ∧ (Nonempty (Plane ≃ₜ H) ∨ Nonempty (ℝ ≃ₜ H))
  avoids : ∀ H ∈ C, Disjoint W H

theorem Sections.definable {W C} (h : Sections W C) : Sphere.Sections W C :=
  ⟨h.gates.definable,h.sphere,h.finite,fun H hH =>
    ⟨(h.cells H hH).1,(h.cells H hH).2.1.definable,(h.cells H hH).2.2⟩,h.avoids⟩

def germs : Set (ℝ → ℝ) :=
  {f | ∃ (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (ξ η : ℝ → Space) (δ : ℝ),
    AnalyticField X ∧ Sections W C ∧ AnalyticAt ℝ ξ 0 ∧ AnalyticAt ℝ η 0 ∧ 0 < δ ∧
    InjOn η (Ioo 0 δ) ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), (ξ r,η (f r)) ∈ successors X W C}

lemma correspondence {f} (h : f ∈ germs) : Correspondence f := by
  obtain ⟨X,W,C,ξ,η,δ,hX,hC,he⟩ := h
  exact ⟨X,W,C,ξ,η,δ,hX,hC.definable,he⟩

def predicates : Named.Predicates := fun k => fields k ∪
  {S | ∃ (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (e : (Fin k → ℝ) →L[ℝ] Pair),
    AnalyticField X ∧ Sections W C ∧ S = e ⁻¹' graphOn univ (forward X W C)}

abbrev language (d : germs → ℝ) := Named.language germs d true predicates

lemma predicates_interpreted (k : ℕ) : predicates k ⊆ Named.allRelations sourceAtoms k := by
  rintro _ (h | ⟨X,W,C,e,hX,hC,rfl⟩)
  · exact fields_interpreted k h
  exact (hC.definable.progression hX).graph.pull e

theorem named_fields (X : Space → Space) (hX : AnalyticField X) :
    Named.Names input (graphOn globe X) ∧
      ∀ n ∈ globe, Named.Names input (graphOn univ (chartField n X)) := by
  constructor
  · exact fun _ e => ⟨Named.Relations.extra _ ⟨X,hX,.inl ⟨e,rfl⟩⟩,fun _ => Iff.rfl⟩
  exact fun n hn _ e => ⟨Named.Relations.extra _ ⟨X,hX,.inr ⟨n,hn,e,rfl⟩⟩,fun _ => Iff.rfl⟩

/-- Simultaneous o-minimality in Mathlib semantics. The single expansion
names all full progression maps and the actual graphs on a short
positive interval for each correspondence germ. -/
theorem speissegger :
    ∃ d : germs → ℝ, (∀ f, 0 < d f) ∧ Named.Minimal (language d) ∧
      (∀ (X : Space → Space), AnalyticField X →
        Named.Names (language d) (graphOn globe X) ∧
        (∀ n ∈ globe, Named.Names (language d) (graphOn univ (chartField n X))) ∧
        ∀ W C, Sections W C → Named.Names (language d) (graphOn univ (forward X W C))) ∧
      ∀ f : germs, ∃ r : (language d).Relations 2, ∀ p : Fin 2 → ℝ,
        RelMap r p ↔ 0 < p 0 ∧ p 0 < d f / 2 ∧ f.val (p 0) = p 1 := by
  obtain ⟨d,hd,hmin⟩ := Named.ominimal source_oMinimal (fun _ h => (correspondence h).definable)
  refine ⟨d,hd,hmin _ _ predicates_interpreted,?_,?_⟩
  · intro X hX
    refine ⟨?_,?_,?_⟩
    · exact fun _ e => ⟨Named.Relations.extra _ (.inl ⟨X,hX,.inl ⟨e,rfl⟩⟩),fun _ => Iff.rfl⟩
    · exact fun n hn _ e =>
        ⟨Named.Relations.extra _ (.inl ⟨X,hX,.inr ⟨n,hn,e,rfl⟩⟩),fun _ => Iff.rfl⟩
    exact fun W C h _ e => ⟨Named.Relations.extra _ (.inr ⟨X,W,C,e,hX,h,rfl⟩),fun _ => Iff.rfl⟩
  intro f
  refine ⟨Named.Relations.transition (Named.Representative.short f (hd f)),fun p => ?_⟩
  change (p 0,p 1) ∈ (Named.Representative.short f (hd f)).graph ↔ _
  rw [Named.Representative.short_graph]
  exact and_assoc

end Speissegger.Sphere.Formulas
