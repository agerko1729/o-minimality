module

public import PeriodCompactLimits.Trivial

@[expose] public section

/-!
# Both tests for every actual meromorphic disc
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

namespace Model
variable {b B M} (a : Model b B M)
include a
theorem tests {l d' : ℕ} {T : MixedFlags.System P l (index d')} (k : Identifies M d' l T)
    (h : MixedFlags.Accepted T D) : BoundaryMixed.Both T D := by
  intro r f hf
  obtain ⟨C,A,g⟩ := BoundaryMixed.chart D.image hf
  obtain ⟨c,t,⟨Y⟩⟩ := ((CurveTest.small A.analytic).and (BoundaryRegular.solutions A C.t (C.matrix D.image.F))).exists
  let u : Frame D c := ⟨C,⟨A,t⟩,Y⟩
  obtain ⟨Q⟩ := u.uniform
  exact ⟨(BoundaryInvariance.local_test T h h C A f g).mpr
    ((BoundaryMixed.unipotent T D C A h Q).mpr (a.free u Q k h)),
    (BoundaryTransport.all D C u.A Y T h Q f g).1.mpr (a.relative u Q T h)⟩

theorem admissible {l m : ℕ} (h : Realized M m l) : Admissible M m l := by
  obtain ⟨T,k,t⟩ := h
  exact ⟨T,k,fun _ D => ⟨t _ D,a.tests k (t _ D)⟩⟩
end Model

end SharpPeriods.CompactLimits
