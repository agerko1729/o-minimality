module

public import PeriodGenericCover.Degree
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public section

/-!
# Automatic intersection tests for isolated rational points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K))

def SmoothSupport (S : Set X) := ∃ (Y : Scheme) (j : Y ⟶ X),
  IsClosedImmersion j ∧ AlgebraicGeometry.Smooth (j ≫ f) ∧ Set.range j = S

theorem empty_support : SmoothSupport f ∅ := by
  let j : (∅ : Scheme) ⟶ X := default
  refine ⟨∅,j,inferInstance,?_,Set.range_eq_empty _⟩
  exact (AlgebraicGeometry.Smooth.iff_forall_exists_isStandardSmooth _).mpr fun x => isEmptyElim x

def RationalPoint (x : X) := ∃ j : Spec (.of K) ⟶ X, j ≫ f = 𝟙 _ ∧ x ∈ Set.range j

theorem rational [IsSeparated f] {x : X} (h : RationalPoint f x) : SmoothSupport f {x} := by
  obtain ⟨j,hj,z,hz⟩ := h
  have : IsClosedImmersion (j ≫ f) := by rw [hj];infer_instance
  refine ⟨_,j,IsClosedImmersion.of_comp j f,by rw [hj];infer_instance,?_⟩
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    have : s = z := Subsingleton.elim (α := PrimeSpectrum K) _ _
    exact this ▸ hz
  · rintro rfl; exact ⟨z,hz⟩

/-- One can also use closed points with any smooth zero-dimensional
representative, without requiring rationality. -/
def Isolated (S : Set X) := S.Finite ∧ ∀ x ∈ S, SmoothSupport f {x}

theorem isolated_rational [IsSeparated f] {S : Set X} (hs : S.Finite) (hr : ∀ x ∈ S, RationalPoint f x) :
    Isolated f S := ⟨hs,fun x hx => rational f (hr x hx)⟩

variable (P : Set X → Prop)

def Enlarged (S : Set X) := P S ∨ S.Subsingleton ∧ SmoothSupport f S

theorem empty_member : Enlarged f P ∅ := .inr ⟨Set.subsingleton_empty,empty_support f⟩

theorem finite_points {S : Set X} (h : Isolated f S) : Built (Enlarged f P) S := by
  obtain ⟨hf,h⟩ := h
  induction S,hf using Set.Finite.induction_on with
  | empty => exact .one (empty_member f P)
  | @insert x s _ _ ih =>
    have a := h x (mem_insert _ _)
    have b := ih (fun y hy => h y (mem_insert_of_mem _ hy))
    rw [insert_eq]
    exact .union (.one (.inr ⟨Set.subsingleton_singleton,a⟩)) b

theorem point_inter {S T : Set X} (h : S.Subsingleton ∧ SmoothSupport f S) :
    Built (Enlarged f P) (S ∩ T) := by
  by_cases he : (S ∩ T).Nonempty
  · obtain ⟨x,hx,ht⟩ := he
    have sub : S ⊆ T := fun _ hy => h.1 hx hy ▸ ht
    rw [inter_eq_left.mpr sub]
    exact .one (.inr h)
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    exact .one (empty_member f P)

variable (hp : ∀ S, P S → SmoothSupport f S)
  (hi : ∀ S T, P S → P T → S ≠ T → Isolated f (S ∩ T))

def pointArrangement : Arrangement f where
  good := Enlarged f P
  member S h := h.elim (hp S) And.right
  inter S T h g := by
    rcases h with a|a
    · rcases g with b|b
      · by_cases he : S = T
        · subst T; rw [inter_self]; exact .one (.inl a)
        · exact finite_points f P (hi _ _ a b he)
      · rw [inter_comm];exact point_inter f P b
    · exact point_inter f P a

include hp hi in
/-- Any finite union, including the empty union, qualifies in all
degrees. Higher intersections are never tested separately. -/
theorem isolated_intersections {ι : Type} (s : Finset ι) (F : ι → Set X)
    (h : ∀ i ∈ s, P (F i)) (k : ℕ) : Tested f (s.sup F) k := by
  refine .inr ⟨pointArrangement f P hp hi,?_⟩
  change Built (Enlarged f P) (s.sup F)
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact .one (empty_member f P)
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact .union (.one (.inl (h _ (Finset.mem_insert_self ..)))) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end SharpPeriods.GenericCover
