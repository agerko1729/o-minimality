module

public import PeriodSaitoDetection.Disc

@[expose] public section

/-!
# Pointwise comparison of graded-polarized variations detects boundary admissibility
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


structure Result : Prop where
  residues : ∀ {c : ℝ} (u : Frame D c) (v : Frame E c) {e : ℕ} {he : 0<e}
    (U : u.Chart he {0}) (Y : v.Chart he {0}),
    ∃ A : Set ℂ,A.Countable ∧ ∀ z∈Hodge.upper,z∉A → ∀ f,
      Morphism T R f → Compares T R u v U Y (coordinates u v z f)
  limits : ∀ {c : ℝ} (u : Frame D c) (v : Frame E c) (B : MatrixOf u v)
    {e : ℕ} {he : 0<e} (U : u.Chart he {0}) (Y : v.Chart he {0}),Constant T R u v B U Y →
    ∀ {z : ℂ} (a : Path z (z+1)) (ha : upper a),
    SaitoExact.Result (linear u v B z) (data T D h u.C u.A u.Y U a ha) (data R E g v.C v.A v.Y Y a ha)
  disc : ∀ {b : Bool},Pointwise T R b → ∀ {r : ℝ} (x : C(punctured r,Schemes.Point S)),Meromorphic x →
    Implies b (BoundaryMixed.Passes T D x) (BoundaryMixed.Passes R E x)
  sub : Pointwise T R true → BoundaryMixed.Both R E → BoundaryMixed.Both T D
  quotient : Pointwise T R false → BoundaryMixed.Both T D → BoundaryMixed.Both R E

theorem result : Result T R h g := by
  refine ⟨fun u v _ _ U Y => detects T R h g u v U Y,?_,fun p => disc T R h g p,
    fun p => both T R h g p,fun p => both T R h g p⟩
  intro c u v B e he U Y w z a ha
  let _ := (frame u z).finiteDimensional
  let _ := (frame v z).finiteDimensional
  exact SaitoExact.verified _ _ _ (acts T R h g u v B U Y a ha w (commutes T R h g u v B U Y w))

def Claims := ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {l m : ℕ} {k j : ℕ → ℤ} {d s : ℤ}
  (T : MixedFlags.System P l k) (R : MixedFlags.System Q m j)
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization Q s}
  (h : MixedFlags.Accepted T D) (g : MixedFlags.Accepted R E), Result T R h g

theorem verified : Claims := @result


end SharpPeriods.SaitoDetection
