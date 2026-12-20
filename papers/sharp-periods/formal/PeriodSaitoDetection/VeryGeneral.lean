module

public import PeriodSaitoDetection.Bundle
public import PeriodSaitoDetection.Transfer
public import PeriodHodgeIncidence.Theorem

@[expose] public section

/-!
# Lifting every rational mixed morphism of a very general fiber to a horizontal map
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


abbrev coordinates (w : ℂ) (f : V P (domain u w) →ₗ[ℂ] V Q (domain v w)) : MatrixOf u v :=
  (frame v w).symm.toLinearMap.comp (f.comp (frame u w).toLinearMap)

theorem recovers (w : ℂ) (f : V P (domain u w) →ₗ[ℂ] V Q (domain v w)) :
    linear u v (coordinates u v w f) w=f := by ext x; simp [linear,coordinates,frame]

include h g
theorem general : ∃ Z : Set ℂ,Z.Countable ∧ ∀ w∈Hodge.upper,w∉Z → ∀ f,
    Morphism T R f → Constant T R u v (coordinates u v w f) U Y := by
  obtain ⟨Z,p,q⟩ := HodgeIncidence.avoid (fun i z => filtration T u z i) (fun i z => filtration R v z i)
    (SaitoSplit.full D u.C u.A u.Y Complex.I) (SaitoSplit.full E v.C v.A v.Y Complex.I)
    (bundle T h u) (bundle R g v) (isPreconnected_iff_preconnectedSpace.mpr inferInstance)
  refine ⟨Z,p,fun w s t f a z e => ?_⟩
  let b := coordinates u v w f
  have y : Connects T R u v b U Y w := by
    apply (identifies T R h g u v b U Y s).mpr
    change Morphism T R (linear u v (coordinates u v w f) w)
    rwa [recovers]
  exact ⟨y.1,y.2.1,q w s t b y.1 y.2.2 z e⟩

def Pointwise (b : Bool) := ∀ x,∃ f : V P x →ₗ[ℂ] V Q x,Morphism T R f ∧ Rank b f
theorem constant (t : Relates u v) {b : Bool} (r : Pointwise T R b) :
    ∃B : MatrixOf u v,Constant T R u v B U Y ∧ Rank b B := by
  obtain ⟨Z,p,q⟩ := general T R h g u v U Y
  obtain ⟨w,s,a⟩ := HodgeIncidence.outside p
  have i (x y : Schemes.Point S) (e : x=y) : ∃f : V P x →ₗ[ℂ] V Q y,Morphism T R f ∧ Rank b f := by
    subst y;exact r x
  have d : domain u w=domain v w := t (Complex.exp (AlgebraicBundle.Arc.logCoord c w))
    ⟨Complex.exp_ne_zero _,by rw [Complex.norm_exp,Real.exp_lt_exp];exact AlgebraicBundle.Arc.left s⟩
  obtain ⟨f,j,k⟩ := i _ _ d
  refine ⟨_,q w s a f j,(equivalent u v _ b w).mpr ?_⟩
  rwa [recovers]


end SharpPeriods.SaitoDetection
