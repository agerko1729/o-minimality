module

public import PeriodBaseChange.Homotopy

@[expose] public section

/-!
# Changes of generators commute with pullback across the base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open AlgebraicPairs Cech Embeddings

namespace Arrow

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A C : Covering m K} {B : Covering m L}

theorem fixed_action (f : Hom A C) (P : Generators A) (Q : Generators C) (k : ℕ) (z : P.H k) :
    (fixed f).action P Q k z = P.action Q f k z := by
  let g := P.lifted Q f
  have he : (fixed g).induced k = (fixed f).action P Q k := by
    apply action_of
    intro i x
    have hh := congrArg (fun a : Hom P.ambient C => a.map i x) (P.realizes Q f)
    change Q.projection i (g.map i x) - f.map i (P.projection i x) ∈ C.ideal i
    change Q.projection i (g.map i x) = f.map i (P.projection i x) at hh
    rw [hh,sub_self]
    exact (C.ideal i).zero_mem
  rw [← he,fixed_induced]
  rfl

theorem canonical_action (P Q : Generators A) (k : ℕ) (z : P.H k) :
    (identity A).action P Q k z = P.canonical Q k z :=
  fixed_action (Hom.id A) P Q k z

variable (f : Arrow u A B) (P P' : Generators A) (Q Q' : Generators B) (k : ℕ) (z : P.H k)

/-- Canonical changes of the ambient embedding commute with
the semilinear action over different base rings. -/
theorem choices :
    f.action P' Q' k (P.canonical P' k z) = Q.canonical Q' k (f.action P Q k z) := by
  rw [← canonical_action,← canonical_action,← action_comp,← action_comp]
  rfl

end Arrow
end SharpPeriods.RelativeBase
