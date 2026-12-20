module

public import PeriodCurveTest.Transfer
public import PeriodCurveTest.Axis
public import PeriodNearby.Theorem

@[expose] public section

/-!
# All transverse directions of the constructed projective atlas pass the curve tests
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Descent AlgebraicChart Boxes Horizontal Horizontal.Principal
open Alteration.Projective

variable {n : ℕ} {F M A : Type} [Field F] [Algebra (FunctionField n) F] [Module.Finite (FunctionField n) F]
  [AddCommGroup M] [Module (FunctionField n) M] [Module F M] [IsScalarTower (FunctionField n) F M]
  [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {m r : ℕ} {U : Calculus F (Fin n)}
  (B : Connection U M) (h : Extends U ordinary) (V : Basis (FunctionField n) M m) (W : Basis F M r)
  (u : Fin n → A) (Y : Fin n → Matrix (Fin r) (Fin r) A) (f : A →+* F)
  {P : CPoly n} {C : Ordinary.Numerators n m}
  (Q : Realization (B.restrict h) V P C)

/-- The test applies before the denominator and the atlas are
chosen, in a frame over the original finite extension. -/
structure Matches : Prop where
  constants : ∀ z, f (algebraMap ℂ A z) = algebraMap (FunctionField n) F (coefficients z)
  parameters : ∀ i, f (u i) = algebraMap (FunctionField n) F (Nil.pos i)
  entries : ∀ i a b, f (Y i a b) = B.matrix W i a b

variable (hf : Matches B W u Y f) (hs : Test u Y)

include Q hf hs in
theorem window (Z : Window P) : Z.Tame C := by
  intro D i hi
  apply (Nearby.axis_iff D i hi _).mpr
  let T := Axis.trait D i hi
  let v := fun j => D.calculus.diff (D.order.symm i) (Z.π D j)
  have hk : Cardinal.mk (Axis.ground D i) ≤ Cardinal.mk ℂ :=
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans (Axis.cardinal D)
  have : CharZero D.Field := charZero_of_injective_ringHom D.embed.injective
  refine transfer B h V W u Y f coefficients Nil.pos hs hf.constants hf.parameters hf.entries
    T (Z.up D) (Axis.scalar D i) hk (Z.up_C D) v ?_ (Z.chain D _) _ rfl ?_
  · intro j
    rw [Nil.pos,Z.up_pol,show Z.bar D (MvPolynomial.X j) = Z.π D j from MvPolynomial.eval₂_X ..]
    rfl
  · have hw : pullMatrix (Z.up D) v ((B.restrict h).matrix V) = Z.action D C (D.order.symm i) := by
      rw [← Q.matrix]
      ext a b
      simp only [pullMatrix_apply,rationalMatrix,map_div₀,Z.up_pol]
      rfl
    rw [hw]
    exact fun _ => rfl

include Q hf hs in
theorem tame (Z : Atlas P) : Z.Tame C := fun i => window B h V W u Y f Q hf hs (Z.W i)

include Q hf hs in
theorem regular : Continuation.Regular P C := by
  obtain ⟨Z⟩ := Alteration.Projective.atlas Q.nonzero
  exact .inr (.inl ⟨Z,tame B h V W u Y f Q hf hs Z⟩)

end SharpPeriods.CurveTest
