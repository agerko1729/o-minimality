module

public import PeriodSaitoDetection.Shift

@[expose] public section

/-!
# Closure of the comparison space under simultaneous monodromy
-/

noncomputable section

namespace SharpPeriods.SaitoDetection

open Set Function Filter Matrix AlgebraicGeometry GeometricPeriods DeligneGeometry
open BoundaryTransport (loop H)
open RelativeBetti.Monodromy (upper punctured)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
open MixedComparison (V)
open BoundaryInvariance (Frame)
open BoundaryProjection (Map)
open BoundaryProjection.Map (Relates MatrixOf)
open SaitoDegree (data original)
open KashiwaraDisc (F point Limit)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {l m : ℕ} {k j : ℕ → ℤ} {d s : ℤ}
  (T : MixedFlags.System P l k) (R : MixedFlags.System Q m j)
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization Q s}
  (h : MixedFlags.Accepted T D) (g : MixedFlags.Accepted R E)
  {c : ℝ} (u : Frame D c) (v : Frame E c) (B : MatrixOf u v)
  {e : ℕ} {he : 0<e} (U : u.Chart he {0}) (Y : v.Chart he {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
local notation "ξ" => point D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "η" => point E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)
local notation "H₁" => H D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "H₂" => H E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)

open BoundaryProjection (Inter)
open SaitoSubvariation (linear at_frame)
open SaitoSplit (Ω)
open Hodge (Vec)
open RationalHodge (fractions)
open SaitoExact (RationalMap)

open BoundaryDisc (power)
open Exponential (Mat turn)
open RationalHodge (Agrees)
open SchmidGeometric (level flat)
open scoped Matrix.Norms.Operator
theorem rotate {A A' : Set (Vec u.r)} {Z Z' : Set (Vec v.r)}
    (w : Agrees (deck u U) A A') (s : Agrees (deck v Y) Z Z')
    (x : MapsTo B A Z) : MapsTo (MonodromyHom.shift (deck u U) (deck v Y) B) A' Z' := by
  intro a b
  apply (s _).mpr
  apply x
  apply (w _).mp
  simpa using b

include h g in
theorem stable (w : Constant T R u v B U Y) :
    Constant T R u v (MonodromyHom.diff (deck u U) (deck v Y) B) U Y := by
  intro z q
  have m := w z q
  refine ⟨fun _ b => WeightRetractions.sub (ordinary R g v z q).full
    (rotate u v B U Y (preserves u U) (RationalHodge.agrees_fractions _ (preserves v Y)) m.1 b) (m.1 b),
    fun k _ b => (center R v Y k).sub_mem
      (rotate u v B U Y (weights T h u U k) (weights R g v Y k) (m.2.1 k) b) (m.2.1 k b),?_⟩
  intro p x b
  have c' : z-e∈Hodge.upper := by simpa [Hodge.upper] using q
  have j' := rotate u v B U Y (moved T u U p c') (moved R v Y p c') ((w _ c').2.2 p)
  rw [sub_add_cancel] at j'
  exact (filtration R v z p).sub_mem (j' b) (m.2.2 p b)

theorem mixed (t : z∈Hodge.upper) (w : Constant T R u v B U Y) :
    (ordinary T h u z t).Maps (ordinary R g v z t) B := by
  obtain ⟨b,i,n⟩ := w z t
  refine ⟨b,?_,n⟩
  rw [weight T h u U t,weight R g v Y t]
  exact i


end SharpPeriods.SaitoDetection
