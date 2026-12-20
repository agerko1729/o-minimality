module

public import PeriodRelativeBettiGeometric.Atlas

@[expose] public section

/-!
# Products on an open cover induce an atlas on the pullback
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set Topology Strata

variable {X Y B Z : Type} (f : X → Y) (g : B → Y) (q : Z → X)

def chartMap (z : Pull (f ∘ q) g) : Pull f g := ⟨(z.1.1,q z.1.2),z.2⟩

theorem chartMap_range : range (chartMap f g q) = locus f g (range q) := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.1.2,rfl⟩
  rintro ⟨y,hy⟩
  exact ⟨⟨(z.1.1,y),(congrArg f hy).trans z.2⟩,Subtype.ext (Prod.ext rfl hy)⟩

variable [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Z]

theorem chartMap_embed (h : IsOpenEmbedding q) : IsOpenEmbedding (chartMap f g q) := by
  refine ⟨?_,?_⟩
  · apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact ((IsEmbedding.id.prodMap h.isEmbedding).comp IsEmbedding.subtypeVal)
  · rw [chartMap_range]
    exact h.isOpen_range.preimage continuous_subtype_val.snd

variable {n : ℕ} (W : Fin n → Type) [∀ i, TopologicalSpace (W i)]
  (e : ∀ i, W i → X) (A : Set X) (b : B)

def Linked (i : Fin n) (x y : W i) :=
  (e i x ∈ A ↔ e i y ∈ A) ∧ ∀ j, e i x ∈ range (e j) ↔ e i y ∈ range (e j)

theorem assemble (he : ∀ i, IsOpenEmbedding (e i)) (hc : ∀ x, f x ∈ range g → ∃ i, x ∈ range (e i))
    (hs : ∀ i, ∃ P : Parallel (f ∘ e i) g (g b), P.Keeps (Linked W e A i)) :
    Nonempty (Covered f g A) := by
  choose P hP using hs
  let M i := Fiber (f ∘ e i) (g b)
  let p (i) : B × M i → Pull f g := chartMap f g (e i) ∘ (P i).product
  have hp (i) : range (p i) = locus f g (range (e i)) := by
    simp only [p,range_comp,(P i).product.surjective.range_eq,image_univ,chartMap_range]
  refine ⟨{ count := n, model := M, map := p,
            embedding := fun i => (chartMap_embed f g _ (he i)).comp (P i).product.isOpenEmbedding,
            covers := ?_, proj := fun _ _ => rfl, relative := ?_, overlaps := ?_ }⟩
  · intro z
    obtain ⟨i,hi⟩ := hc z.1.2 ⟨z.1.1,z.2.symm⟩
    exact ⟨i,(hp i).symm ▸ hi⟩
  · exact fun i x y z => (hP i x z).1.symm.trans (hP i y z).1
  · intro i j x y z
    rw [hp j]
    exact ((hP i x z).2 j).symm.trans ((hP i y z).2 j)

end SharpPeriods.RelativeBetti.Geometric
