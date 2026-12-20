module

public import PeriodRelativeBettiPerverse.Heart
public import PeriodRelativeBettiPerverse.Exact

@[expose] public section

/-!
# The triangulated subcategory with finite locally constant cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open DerivedCategory.HomologySequence
attribute [local instance] HasDerivedCategory.standard

variable (K : Type) [Field K] (T : TopCat.{0})

abbrev D := DerivedCategory (Sh K T)
abbrev system : ObjectProperty (Sh K T) := LocalSystem
def smooth : ObjectProperty (D K T) := fun X => ∀ i, system K T ((H _ i).obj X)

instance : (smooth K T).IsClosedUnderIsomorphisms where
  of_iso e h n := (system K T).prop_of_iso ((H _ n).mapIso e) (h n)

instance : (smooth K T).ContainsZero where
  exists_zero := ⟨_,isZero_zero _,fun i => zero_system _ ((H _ i).map_isZero (isZero_zero _))⟩

def shifted (a i : ℤ) : shiftFunctor (D K T) a ⋙ H _ i ≅ H _ (a+i) :=
  Functor.ShiftSequence.shiftIso (F := H (Sh K T) 0) a i (a+i) rfl

instance : (smooth K T).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun X h i =>
    (system K T).prop_of_iso ((shifted K T a i).app X).symm (h (a+i))⟩

theorem middle (V : Triangle (D K T)) (hV : V ∈ distTriang _) (h₁ : smooth K T V.obj₁) (h₃ : smooth K T V.obj₃) :
    smooth K T V.obj₂ := by
  intro n
  let a := δ V (n-1) n
  let b := (H _ n).map V.mor₁
  let c := (H _ n).map V.mor₂
  let d := δ V n (n+1)
  exact five a b c d (of_exact (exact₁ V hV (n-1) n)) (of_exact (exact₂ V hV n))
    (of_exact (exact₃ V hV n (n+1))) (h₃ (n-1)) (h₁ n) (h₃ n) (h₁ (n+1))

instance : (smooth K T).IsTriangulatedClosed₂ where
  ext₂' V hV h₁ h₃ := (smooth K T).le_isoClosure _ (middle K T V hV h₁ h₃)

instance : (smooth K T).IsTriangulated := ⟨⟩

instance (d : ℤ) : (smooth K T).HasInducedTStructure (uniform d (Sh K T)) := by
  let s := uniform d (Sh K T)
  refine ObjectProperty.HasInducedTStructure.mk' fun X hX n => ⟨fun k => ?_,fun k => ?_⟩
  · by_cases hk : k ≤ n-d
    · exact (system K T).prop_of_iso (((uniformBounds _ d).lower n k hk).app X).symm (hX k)
    exact zero_system _ ((support d _ _ n).mp (s.isLE_truncLE_obj X n n) k (by omega))
  by_cases hk : n-d ≤ k
  · exact (system K T).prop_of_iso (((uniformBounds _ d).upper n k hk).app X) (hX k)
  exact zero_system _ ((cosupport d _ _ n).mp (s.isGE_truncGE_obj X n n) k (by omega))

end SharpPeriods.RelativeBetti.Perverse
