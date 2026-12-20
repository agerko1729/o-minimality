module

public import PeriodCompactLimits.Variation

@[expose] public section

/-!
# Admissibility of a two-weight comparison with regular period generators
-/

noncomputable section

namespace SharpPeriods.CompactLimits

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open CompactRows (Motion High value Extends Move line Regular)
open HodgeWeights (Flag)
open BoundaryInvariance (Frame)
open Matrix
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)
  {ι : Type} [Fintype ι] (b : ι → Sect P) (B : Motion P X n)
  {e : ℕ} {he : 0<e} (Q : u.Chart he {0})



open DeligneStrata (Structure)
open DeligneSystems (Admissible Realized Identifies index)
variable (M : Structure P)

structure Result : Prop where
  monodromy : ∀ {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c),
    u.Y.M=1 ∧ ∀ {e : ℕ} {he : 0<e} (Q : u.Chart he {0}),Q.B=0
  strata : (∀ x,LinearIndependent ℂ fun i => b i x) → 1≤P.degree → DeligneStrata.Variation M
  disc : ∀ {l m : ℕ} {T : MixedFlags.System P l (index m)},Identifies M m l T →
    ∀ {d : ℤ} {D : PerversePeriods.Realization P d},MixedFlags.Accepted T D → BoundaryMixed.Both T D
  global : ∀ {l m : ℕ},Realized M m l → Admissible M m l

theorem result (t : Model b B M) : Result b M :=
  ⟨fun u => ⟨t.deck u,fun Q => t.residue u Q⟩,t.variation,fun k _ _ h => t.tests k h,t.admissible⟩

def Claims := ∀ {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ} {ι : Type} [Fintype ι]
    (b : ι → Sect P) (B : Motion P X n) (M : Structure P),Model b B M → Result b M

theorem verified : Claims := @result

end SharpPeriods.CompactLimits
