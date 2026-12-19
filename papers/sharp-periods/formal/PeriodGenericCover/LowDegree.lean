module

public import PeriodGenericCover.Points

@[expose] public section

/-!
# Finite unions of smooth supports in degrees zero and one
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K))
  {S : Set X} {ι : Type} [Fintype ι] (F : ι → Set X)

theorem smooth_test (hs : SmoothSupport f S) (k : ℕ) : Tested f S k := by
  left
  refine ⟨{ Label := Unit, finite := inferInstance, someLabel := inferInstance, piece := fun _ => S,
            covers := Finset.sup_const Finset.univ_nonempty _, faces := ?_ }⟩
  intro t ht _
  rw [Finset.inf_const ht]
  exact hs

theorem zero_test (h : ∀ i, SmoothSupport f (F i)) : Tested f (Finset.univ.sup F) 0 := by
  cases isEmpty_or_nonempty ι with
  | inl e =>
    have hz : (Finset.univ : Finset ι) = ∅ := by ext x;exact isEmptyElim x
    rw [hz,Finset.sup_empty]
    exact smooth_test f (empty_support f) 0
  | inr e =>
    left
    refine ⟨{ Label := ι, finite := inferInstance, someLabel := e, piece := F, covers := rfl, faces := ?_ }⟩
    intro t ht hk
    have hn := Finset.card_pos.mpr ht
    have he : t.card = 1 := by omega
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp he
    rw [Finset.inf_singleton]
    exact h x

variable (V : Member X)

/-- Any closed marking, even irreducible and singular. -/
theorem zero_pair (h : ∀ i, SmoothSupport f (F i)) (e : Finset.univ.sup F = Set.range (V.f 0)) :
    Eligible f V 0 := ⟨e ▸ zero_test f F h,fun g => (g rfl).elim⟩

/-- There is no condition on the intersections of marked components. -/
theorem one_pair (hs : SmoothSupport f (Set.range (V.f 0)))
    (h : ∀ i, SmoothSupport f (F i)) (e : Finset.univ.sup F = Set.range (V.f 1)) :
    Eligible f V 1 := ⟨smooth_test f hs 1,fun _ => e ▸ zero_test f F h⟩

end SharpPeriods.GenericCover
