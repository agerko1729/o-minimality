module

public import PeriodGenericCover.RelativeOpens

@[expose] public section

/-!
# Every intrinsic affine cover gives an eligible diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K))
  (V : Member X) {m : ℕ}

theorem marking : IsClosedImmersion V.mark := by
  have : IsClosedImmersion (V.mark ≫ V.f 0) := by rw [V.commutes];infer_instance
  exact IsClosedImmersion.of_comp _ (V.f 0)

theorem open_extension (W : (V.Y 0).Opens) : ∃ U : X.Opens, V.f 0 ⁻¹ᵁ U = W := by
  let j := V.f 0
  have e := j.isClosedEmbedding
  have h : IsClosed (j '' (W : Set (V.Y 0))ᶜ) := e.isClosedMap _ W.isOpen.isClosed_compl
  refine ⟨⟨_,h.isOpen_compl⟩,?_⟩
  apply SetLike.coe_injective
  change j ⁻¹' (j '' (W : Set (V.Y 0))ᶜ)ᶜ = _
  rw [preimage_compl,preimage_image_eq _ e.injective,compl_compl]

theorem inverse_mark (U : X.Opens) : V.f 1 ⁻¹ᵁ U = V.mark ⁻¹ᵁ (V.f 0 ⁻¹ᵁ U) := by
  rw [← V.commutes]
  rfl

/-- Start from any finite affine open cover of the first member,
without a prescribed extension of the opens to the ambient scheme. -/
theorem intrinsic [∀ i, Scheme.IsSeparated (V.Y i)] [LocallyOfFiniteType f]
    (W : Fin m → (V.Y 0).Opens) (ha : ∀ i, IsAffineOpen (W i)) (hc : ∀ x : V.Y 0, ∃ i, x ∈ W i) :
    ∃ (U : Opens X m) (A : Covering m K),
      (∀ i, V.f 0 ⁻¹ᵁ U i = W i ∧ V.f 1 ⁻¹ᵁ U i = V.mark ⁻¹ᵁ W i) ∧
      Covers V U ∧ Nonempty (Realizes f V U A) ∧ ∀ i, Algebra.FiniteType K (A.ring i) := by
  choose U hU using fun i => open_extension V (W i)
  have hz (i : Fin m) : V.f 1 ⁻¹ᵁ U i = V.mark ⁻¹ᵁ W i := by rw [inverse_mark,hU]
  have := marking V
  have e (i : Fin 2) (j : Fin m) : IsAffineOpen (V.f i ⁻¹ᵁ U j) := by
    by_cases h : i = 0
    · subst i;rw [hU];exact ha j
    · have h' : i = 1 := by omega
      subst i;rw [hz];exact (ha j).preimage _
  obtain ⟨A,⟨D⟩⟩ := construct f V U e
  refine ⟨U,A,fun i => ⟨hU i,hz i⟩,?_,⟨D⟩,D.finite⟩
  intro x
  obtain ⟨i,hi⟩ := hc x
  exact ⟨i,show x ∈ V.f 0 ⁻¹ᵁ U i by rwa [hU]⟩

end SharpPeriods.GenericCover
