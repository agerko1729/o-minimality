module

public import PeriodLogarithmicFlags.Width

@[expose] public section

/-!
# Canonical extension and admissibility for logarithmic mixed structures
-/

noncomputable section

namespace SharpPeriods.LogarithmicFlags

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}



def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n l : ℕ}
    (A : Frame P m n) {d : ℤ} (R : PerversePeriods.Realization P d),
  (∀ {k : ℕ → ℤ} (T : MixedFlags.System P l k),Adapted A T → MixedFlags.Accepted T R →
    BoundaryMixed.MeromorphicTest T R ∧ BoundaryMixed.Algebraic T R) ∧
  ∀ {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ}
    (w : AdmissibleBetti.Weights W c) (b : TateVariation.Bounded w) (F : ℤ → HodgeWeights.Flag P)
    (a : ℕ → ℤ) (u : TateVariation.Cuts W F a),Adapted A (TateVariation.system w b F a u) → Narrow F →
      MixedFlags.Accepted (TateVariation.system w b F a u) R ∧ BoundaryMixed.Both (TateVariation.system w b F a u) R

theorem verified : Claims := fun A _ R =>
  ⟨fun T h v => ⟨h.arcs R v,(BoundaryMixed.detect T R v).mpr (h.arcs R v)⟩,
   fun w b F a u => tate F w b a u A R⟩


end SharpPeriods.LogarithmicFlags
