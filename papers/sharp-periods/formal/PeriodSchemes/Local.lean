module

public import PeriodSchemes.Travel
public import PeriodSchemes.Comparison
public import PeriodSchemes.Existence

@[expose] public section

/-!
# Affine base changes and local algebraic diagrams compute the original transport
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

variable {X Y S : Space} {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]

namespace Regions

variable {C : Cover X m} {f : Y ⟶ X}
  (T : Regions C f) (p : X ⟶ affine K) (E : AffineRings.Layout (T.covering p).cochains) (k : ℕ)
  {s t : Point (affine K)} (γ : Path s t) (c : betti p f s k) (d : betti p f t k)

theorem travels :
    E.bundle.Travels (γ.map (continuous_coordinates E.base)) k ((T.comparison p E k s).symm c)
      ((T.comparison p E k t).symm d) ↔ Travels p f k γ c d :=
  (T.comparison_travels p E k _ _ _).trans (slot_travels p f E.base k γ c d).symm

end Regions

variable (p : X ⟶ S) (f : Y ⟶ X) (u : affine K ⟶ S)

/-- This applies to every affine chart of an arbitrary base and
also to regular changes of parameters. -/
theorem local_diagram [Algebra.FiniteType ℂ K] [LocallyOfFiniteType p.left] [QuasiCompact p.left]
    [IsSeparated p.left] [IsClosedImmersion f.left] :
    ∃ m, ∃ C : Cover (pull p u) m, ∃ T : Regions C (pullMap p u f),
      Nonempty (AffineRings.Layout (T.covering (pr₂ p u)).cochains) :=
  finite_type (pr₂ p u) (pullMap p u f)

namespace Local

variable [LocallyOfFiniteType S.hom] {C : Cover (pull p u) m} (T : Regions C (pullMap p u f))
  (E : AffineRings.Layout (T.covering (pr₂ p u)).cochains) (k : ℕ)

def comparison (s : Point (affine K)) :
    (E.bundle.fiber (atSlot s E.base)).H k ≃ betti p f (along u s) k :=
  (T.comparison (pr₂ p u) E k s).trans (rebase p f k u s)

variable {s t : Point (affine K)} (γ : Path s t) (c : betti p f (along u s) k) (d : betti p f (along u t) k)

theorem travels :
    E.bundle.Travels (γ.map (continuous_coordinates E.base)) k
      ((comparison p f u T E k s).symm c) ((comparison p f u T E k t).symm d) ↔
    Travels p f k (γ.map (continuous_along u)) c d := by
  have h := (T.travels (pr₂ p u) E k γ ((rebase p f k u s).symm c) ((rebase p f k u t).symm d)).trans
    (base_travels p f k u γ _ _)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h

end Local
end SharpPeriods.Schemes
