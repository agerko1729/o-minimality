module

public import PeriodSaitoDetection.Projector

@[expose] public section

/-!
# Unipotent monodromy splits every invariant Hodge subobject on its grades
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
open SchmidGeometric (low high)
local notation "σ" => SchmidFrames.scale Hodge.i_upper he
local notation "ζ" => (e:ℂ)*Complex.I
local notation "M" => ordinary T h u ζ σ
variable (i : Fin l) {r : ℕ} (Z : SchmidGeometric.Frame T D u.C u.A u.Y U i r)
local notation "C" => SchmidGeometric.pure T D h (Frame.C u) (Frame.A u) (Frame.Y u) U i Z
local notation "N" => SchmidGeometric.N T D (Frame.C u) (Frame.A u) (Frame.Y u) U i Z

include h in
theorem induces : MonodromyHom.Induces Z (deck u U) (columns N 1) := by
  constructor
  · have j := weights T h u U (k i)
    rw [←weight T h u U σ,upper_eq T h u U] at j
    exact fun _ b => (j _).mpr b
  intro x b
  change Z.q (x ᵥ* power U.B turn)=NormedSpace.exp ((1:ℂ) • N) *ᵥ Z.q x
  simpa only [one_mul] using SchmidGeometric.project T D h u.C u.A u.Y U i Z 1 x b

theorem complemented (A : Submodule ℂ (Vec u.r)) (s' : (MixedSubobjects.ofMixed M).Sub A)
    (t : MapsTo (columns N 1) (Z.layer A) (Z.layer A)) : MonodromyHom.Split (columns N 1) (Z.layer A) := by
  have w := Hodge.i_upper
  have n : Hodge.Polarized (T.n i) (C).Q (fun j => (C).P j Complex.I) :=
    ⟨(C).first _ w,(C).last _ w,(C).nested _ w,(C).orth _ w,(C).pos _ w⟩
  apply MonodromyHom.polarized (projection T h u U i Z A s') n _ _ t
  intro x y
  apply MonodromyHom.gram_iso («M»:=power N 1)
  unfold power
  rw [one_smul]
  exact (SchmidGeometric.deck T D h u.C u.A u.Y U i Z).isometry

theorem grade (p : ℤ) : MonodromyHom.Grade M (deck u U) p := by
  by_cases a : ∃i:Fin l,k i=p
  · obtain ⟨j',rfl⟩ := a
    right
    have t := (M).up (sub_le_self (k j') zero_le_one)
    rw [upper_eq T h u U,lower_eq T h u U] at t ⊢
    obtain ⟨n,A,_⟩ := SchmidCoordinates.frame t (M).up (M).bounds.1.choose_spec (M).bounds.2.choose_spec 0
    exact ⟨n,A,_,induces T h u U j' A,complemented T h u U j' A⟩
  left
  rw [weight T h u U σ]
  exact KashiwaraWeights.empty _ _ p (fun i b => a ⟨i,b⟩)


end SharpPeriods.SaitoDetection
