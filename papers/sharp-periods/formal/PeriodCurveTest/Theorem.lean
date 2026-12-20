module

public import PeriodCurveTest.Equivalence
public import PeriodCurveTest.Graph

@[expose] public section

/-!
# Curve criteria for analytic continuation of algebraic connections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open AlgebraicChart Descent Horizontal.Principal Exponential

theorem Trait.unique {R L : Type} [CommRing R] [Field L] [Algebra ℂ L] [Algebra R L]
    {T U : Trait ℂ R L} (ht : T.t = U.t) : T = U := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap ℂ L).injective
  have hd : U.diff.op = T.diff.op := by
    apply AddMonoidHom.ext
    intro x
    exact unique_curve (RingHom.id L) T.diff U.diff T.finite
      (fun c => (U.scalar c).trans (T.scalar c).symm)
      (show U.diff.op (algebraMap R L T.t) = T.diff.op (algebraMap R L T.t) by rw [T.parameter,ht,U.parameter]) x
  have he : U.diff = T.diff := by
    generalize U.diff = D at hd ⊢
    generalize T.diff = E at hd ⊢
    cases D; cases E; cases hd; rfl
  cases T; cases U; cases ht; cases he; rfl

/-- A full chart criterion. The parameter dimension and the
rank are arbitrary, and the algebra need not be reduced. -/
structure Claims : Prop where
  places : ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L],
    (∀ T : Trait ℂ R L, Nonempty (Model ℂ R) ∧ Nonempty (Expansion T)) ∧
    (Model ℂ R → ∀ t : R, Irreducible t → ∃! T : Trait ℂ R L, T.t = t)
  arcs : ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (c : ℝ) (γ : Arc K c),
    Nonempty γ.Place
  criterion : ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (n r : ℕ)
    (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K),
    Test u Y ↔ Stable u Y ∧ Monodromy u Y
  equation : ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (n a r : ℕ)
    (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K) (A : Affine n a)
    (P : Point.Equation A r) (T : Point.Component A) (f : K →ₐ[ℂ] T.K),
    (∀ i, f (u i) = algebraMap (FunctionField n) T.K (Nil.pos i)) →
    (∀ i a b, f (Y i a b) = P.atPoint T i a b) →
    General.Semialgebraic A → Descent.Regular A P.localMatrix →
    Stable u Y → Monodromy u Y → GraphsOn A P.localMatrix 1

theorem verified : Claims where
  places R L _ _ _ _ _ _ _ _ _ := by
    refine ⟨fun T => ⟨T.model,T.expansion⟩,fun C _ ht => ?_⟩
    obtain ⟨U,hu⟩ := C.trait (L := L) ht
    exact ⟨U,hu,fun _ h => Trait.unique (h.trans hu.symm)⟩
  arcs _ _ _ _ _ γ := γ.place
  criterion _ _ _ _ _ _ _ _ := test_iff
  equation _ _ _ _ _ _ _ u Y _ P T f hu hy hA h hs hm := equation u Y P T h hA f hu hy (hs.test hm)

end SharpPeriods.CurveTest
