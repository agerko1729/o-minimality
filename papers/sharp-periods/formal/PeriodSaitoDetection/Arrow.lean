module

public import PeriodSaitoSubvariation
public import PeriodSplitSymmetry

@[expose] public section

/-!
# Individual mixed morphisms written in two horizontal frames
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

abbrev domain (u : Frame D c) (z : ℂ) := point D u.C u.A u.Y z
abbrev frame (u : Frame D c) (z : ℂ) := H D u.C u.A u.Y z
abbrev lattice (u : Frame D c) := SaitoSplit.Rational D u.C u.A u.Y Complex.I
abbrev filtration (z : ℂ) := SaitoSplit.Flag T D u.C u.A u.Y z
abbrev cuts := BoundaryTransport.W D u.C u.A u.Y T U
abbrev center := KashiwaraWeights.steps (cuts T u U) (KashiwaraDisc.centers k)
abbrev lift := linear u v B
def Morphism {x y : Schemes.Point S} (f : V P x →ₗ[ℂ] V Q y) :=
  RationalMap f (P.lattice.carrier x) (Q.lattice.carrier y) ∧
    (∀k,MapsTo f (original T x k) (original R y k)) ∧ (∀p,MapsTo f (T.G p x) (R.G p y))

def Connects (z : ℂ) := RationalMap B (lattice u) (lattice v) ∧
    (∀k,MapsTo B (center T u U k) (center R v Y k)) ∧
    (∀p,MapsTo B (filtration T u z p) (filtration R v z p))
def Constant := ∀z∈Hodge.upper,Connects T R u v B U Y z

include h in
theorem match_weight (a : 0<z.im) (n : ℤ) : RationalHodge.Agrees (frame u z) (center T u U n) (original T (domain u z) n) := by
  have w := SaitoDegree.transfer_steps (c:=KashiwaraDisc.centers k) (frame u z).toLinearMap
    (BoundaryMixed.weights T (domain u z)) (KashiwaraRank.weight T D h u.C u.A u.Y U a)
  intro x
  unfold original
  rw [←w n]
  exact ⟨fun ⟨v,b,t⟩ => (frame u z).injective t ▸ b,fun b => ⟨x,b,rfl⟩⟩

theorem integrals (a : 0<z.im) : RationalHodge.Agrees (frame u z) (lattice u) (P.lattice.carrier (domain u z)) :=
  SaitoSplit.lattice D u.C u.A u.Y Hodge.i_upper a

theorem through {A : Set (Vec u.r)} {C : Set (Vec v.r)} {J : Set (V P (domain u z))} {K : Set (V Q (domain v z))}
    (a : RationalHodge.Agrees (frame u z) A J) (b : RationalHodge.Agrees (frame v z) C K) :
    MapsTo B A C ↔ MapsTo (lift u v B z) J K := by
  constructor
  · intro f x q
    obtain ⟨w,rfl⟩ := (frame u z).surjective x
    rw [show lift u v B z (frame u z w)=frame v z (B w) from at_frame _ _ _ _ _]
    exact (b _).mpr (f ((a _).mp q))
  intro f w q
  apply (b _).mp
  rw [←show lift u v B z (frame u z w)=frame v z (B w) from at_frame _ _ _ _ _]
  exact f ((a _).mpr q)

include h g in
theorem identifies (t : 0<z.im) : Connects T R u v B U Y z ↔ Morphism T R (lift u v B z) :=
  and_congr (through u v B (integrals u t) (RationalHodge.agrees_fractions _ (integrals v t)))
    (and_congr (forall_congr' fun _ => through u v B (match_weight T h u U t _) (match_weight R g v Y t _))
      (forall_congr' fun _ => through u v B (fun _ => Iff.rfl) (fun _ => Iff.rfl)))


end SharpPeriods.SaitoDetection
