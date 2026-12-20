module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

@[expose] public section

/-!
# Support and cosupport for a single stratum
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  (s : TStructure C) (d : ℤ)

/-- For a single stratum of complex dimension `d`, inclusion
of the stratum is the identity, so both perverse bounds use
ordinary degree `n-d`. -/
def translate : TStructure C where
  le n := s.le (n-d)
  ge n := s.ge (n-d)
  le_shift n a n' h := s.le_shift _ _ _ (by omega)
  ge_shift n a n' h := s.ge_shift _ _ _ (by omega)
  zero' _ _ f hx hy := s.zero_of_isLE_of_isGE f (0-d) (1-d) (by omega) ⟨hx⟩ ⟨hy⟩
  le_zero_le := s.le_monotone (by omega)
  ge_one_le := s.ge_antitone (by omega)
  exists_triangle_zero_one A := s.exists_triangle A _ _ (by omega)

variable (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A]

abbrev standard : TStructure (DerivedCategory A) := DerivedCategory.TStructure.t
abbrev uniform := translate (standard A) d
abbrev H := DerivedCategory.homologyFunctor A
abbrev single := DerivedCategory.singleFunctor A

variable (X : DerivedCategory A) (n : ℤ)

theorem le_iff : (uniform d A).IsLE X n ↔ X.IsLE (n-d) :=
  ⟨fun h => ⟨h.le⟩,fun h => ⟨h.le⟩⟩

theorem ge_iff : (uniform d A).IsGE X n ↔ X.IsGE (n-d) :=
  ⟨fun h => ⟨h.ge⟩,fun h => ⟨h.ge⟩⟩

theorem support : (uniform d A).IsLE X n ↔ ∀ i > n-d, IsZero ((H A i).obj X) :=
  (le_iff d A X n).trans (DerivedCategory.isLE_iff _ _)

theorem cosupport : (uniform d A).IsGE X n ↔ ∀ i < n-d, IsZero ((H A i).obj X) :=
  (ge_iff d A X n).trans (DerivedCategory.isGE_iff _ _)

theorem single_heart (V : A) : (uniform d A).heart ((single A (-d)).obj V) := by
  change (standard A).le (0-d) _ ∧ (standard A).ge (0-d) _
  rw [zero_sub]
  exact ⟨(standard A).le_of_isLE _ _,(standard A).ge_of_isGE _ _⟩

end SharpPeriods.RelativeBetti.Perverse
