module

public import PeriodSaitoDetection.Grade
public import PeriodSaitoDetection.VeryGeneral

@[expose] public section

/-!
# Every horizontal rational comparison intertwines the normalized residues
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
include h g in
theorem commutes (t : Constant T R u v B U Y) : Inter B U.B Y.B := by
  let w := SchmidFrames.scale Hodge.i_upper he
  have p : Inter B (power U.B turn) (power Y.B turn) :=
    MonodromyHom.rigid (ordinary T h u _ w) (ordinary R g v _ w) (deck u U) (deck v Y) (nil u U) (nil v Y)
      (grade T h u U) (grade R g v Y) (fun f => Constant T R u v f U Y)
      (fun f => mixed T R h g u v f U Y w) (fun f => stable T R h g u v f U Y) t
  exact p.residue BoundaryLattice.zero_separate U.labels Y.labels

def Compares (B' : MatrixOf u v) := Constant T R u v B' U Y ∧ Inter B' U.B Y.B

include h g in
theorem detects : ∃ A : Set ℂ,A.Countable ∧ ∀ z∈Hodge.upper,z∉A → ∀ f,
    Morphism T R f → Compares T R u v U Y (coordinates u v z f) := by
  obtain ⟨A,p,q⟩ := general T R h g u v U Y
  refine ⟨A,p,fun z a b f r => ?_⟩
  have t := q z a b f r
  exact ⟨t,commutes T R h g u v _ U Y t⟩

include h g in
theorem comparison (s' : Relates u v) {b : Bool} (p : Pointwise T R b) :
    ∃B' : MatrixOf u v,Compares T R u v U Y B' ∧ Rank b B' := by
  obtain ⟨f,t,i⟩ := constant T R h g u v U Y s' p
  exact ⟨f,⟨t,commutes T R h g u v _ U Y t⟩,i⟩


end SharpPeriods.SaitoDetection
