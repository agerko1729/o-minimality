module

public import PeriodCurveTest.Projective
public import PeriodPoint.Theorem

@[expose] public section

/-!
# Definability on the whole étale chart from tests on complex curves
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Descent AlgebraicChart Boxes Horizontal Horizontal.Principal

variable {n a r : ℕ} {A : Affine n a}
  {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K)

theorem graphs {F M : Type} [Field F] [Algebra (FunctionField n) F] [Module.Finite (FunctionField n) F]
    [AddCommGroup M] [Module (FunctionField n) M] [Module F M] [IsScalarTower (FunctionField n) F M]
    {U : Calculus F (Fin n)} {G : Generic U A} {B : Connection U M} {W : Basis F M r}
    (f : K →+* F) (T : ∀ i, Entries G (B.matrix W i)) {d : ℕ} (H : Basis (FunctionField n) F d)
    (hG : G.Generates) (hA : General.Semialgebraic A) (hf : Matches B W u Y f) (hs : Test u Y) :
    GraphsOn A (actual T) 1 := by
  let E := induced H W
  obtain ⟨P,C,Q⟩ := exists_realization (B.restrict G.liftDeriv) E
  exact Nearby.unrestricted T Q hG hA (regular B G.liftDeriv E W u Y f Q hf hs)

theorem equation (P : Point.Equation A r) (T : Point.Component A)
    (h : Descent.Regular A P.localMatrix) (hA : General.Semialgebraic A)
    (f : K →ₐ[ℂ] T.K)
    (hu : ∀ i, f (u i) = algebraMap (FunctionField n) T.K (Nil.pos i))
    (hy : ∀ i a b, f (Y i a b) = P.atPoint T i a b)
    (hs : Test u Y) : GraphsOn A P.localMatrix 1 := by
  let B := P.connection T h
  let W := LinearEquiv.refl T.K (Row T.K r)
  have he : B.matrix W = P.atPoint T := funext (P.matrix T h)
  have hf : Matches B W u Y f.toRingHom :=
    ⟨fun z => (f.commutes z).trans (T.coordinates.constants z),hu,fun i j k => by rw [he]; exact hy i j k⟩
  exact graphs u Y f.toRingHom (P.presentation T B W he) T.frame T.generates hA hf hs

end SharpPeriods.CurveTest
