module

public import PeriodDerivedImage.Map
public import PeriodDerivedImage.DirectSum
public import PeriodDerivedImage.Flasque
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

@[expose] public section

/-!
# Direct image of a bounded below acyclic complex of flasque sheaves
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

variable {X Y : TopCat.{0}}

open TopCat.Sheaf (IsFlasque)
variable {K L : CochainComplex (Sh X) ℤ}

def Flasque (K : CochainComplex (Sh X) ℤ) : Prop := ∀ i, IsFlasque (K.X i)

variable (n : ℤ) [K.IsStrictlyGE n] (s : Flasque K) (h : K.Acyclic)

include n s h in
/-- Starting with the zero cycles below the bound, each subsequent
cycle sheaf is the quotient in a short exact sequence. -/
theorem cycles_flasque (i : ℤ) : IsFlasque (K.cycles i) := by
  have start (m : ℤ) (hm : m < n) : IsFlasque (K.cycles m) :=
    zero_flasque (IsZero.of_mono (K.iCycles m) (K.isZero_of_isStrictlyGE n m hm))
  rcases lt_or_ge i (n-1) with hi | hi
  · exact start _ (by omega)
  induction i, hi using Int.leInduction with
  | base => exact start _ (by omega)
  | succ i hi ih =>
    have : IsFlasque (row K i).X₁ := ih
    have : IsFlasque (row K i).X₂ := s i
    exact quotient_flasque (row_short K i (h _))

include n s h in
theorem push_acyclic (f : X ⟶ Y) : ((onComplex (push f)).obj K).Acyclic := by
  intro j
  have ep (i : ℤ) : Epi ((push f).map (K.toCycles i (i+1))) := by
    have : IsFlasque (row K i).X₁ := cycles_flasque n s h i
    exact (push_short (row_short K i (h _)) f).epi_g
  have t := map_exact K (push f) (j-1) (j-1+1) rfl (ep (j-1))
  rwa [sub_add_cancel] at t

end SharpPeriods.DerivedImage
