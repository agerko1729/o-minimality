module

public import PeriodCurveTest.Trait
public import PeriodHodge.Exponents
public import Mathlib.Analysis.Meromorphic.Basic

@[expose] public section

/-!
# Regularity on algebraic curves and the actual local monodromy on punctured discs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter

/-- The disc is punctured and has radius $\exp c$. Its map to
complex points need only extend meromorphically at the origin.
Each regular function pulls back to an algebraic germ. The
values outside the disc have no significance. -/
structure Arc (K : Type) [CommRing K] [Algebra ℂ K] (c : ℝ) where
  point : ℂ → (K →ₐ[ℂ] ℂ)
  analytic : ∀ (a : K) (z : ℂ), z ≠ 0 → ‖z‖ < Real.exp c → AnalyticAt ℂ (fun x => point x a) z
  meromorphic : ∀ a : K, MeromorphicAt (fun x => point x a) 0
  algebraic : ∀ a : K, ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ), P.eval₂ (Polynomial.evalRingHom z) (point z a) = 0

variable {K : Type} [CommRing K] [Algebra ℂ K] {n r : ℕ}
  (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K)

/-- Regular singularity of each curve pullback, in the formulation
using a logarithmic lattice. The residue is unrestricted. -/
def Stable : Prop :=
  ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
    (T : Trait ℂ R L) (f : K →ₐ[ℂ] L), ∃ P : Submodule R (Row L r),
      P.FG ∧ Nearby.Full T.t P ∧ ∀ x ∈ P, (T.pull u Y f.toRingHom).op x ∈ P

def Arc.matrix {c : ℝ} (A : Arc K c) (z : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => ∑ k, (z * deriv (fun x => A.point x (u k)) z) * A.point z (Y k i j)

/-- Quasi-unipotence of the deck transformation of a fundamental
solution of the original equation, in the logarithmic variable. -/
def Monodromy : Prop :=
  ∀ (c : ℝ) (A : Arc K c) (F : Disc.LogSolution (A.matrix u Y) c), Exponential.QuasiUnipotent F.M

theorem Test.stable {u : Fin n → K} {Y : Fin n → Matrix (Fin r) (Fin r) K}
    (h : Test u Y) : Stable u Y := by
  intro R L _ _ _ _ _ _ _ _ _ T f
  obtain ⟨P,_,hp,hf,hs⟩ := h R L T f
  exact ⟨P,hp,hf,fun _ hx => hs.stable hx⟩

end SharpPeriods.CurveTest
