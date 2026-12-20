module

public import PeriodSaitoDetection.Shifted

@[expose] public section

/-!
# Orthogonal Hodge projectors preserve every mixed subobject on its weight grades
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
theorem chain : KashiwaraWeights.Chain (cuts T u U) (KashiwaraDisc.centers k) :=
  let w := SaitoSplit.chain T D h u.C u.A u.Y U
  ⟨w.first,w.last,w.weights,SaitoNearby.strict_centers T⟩

theorem upper_eq : (M).W (k i)=high T D u.C u.A u.Y U i := by
  rw [weight T h u U σ]
  exact (chain T h u U).exact_step i

theorem lower_eq : (M).W (k i-1)=low T D u.C u.A u.Y U i := by
  rw [weight T h u U σ]
  exact (chain T h u U).previous i

theorem commute (x : Vec u.r) :
    MixedStrictness.starV P (domain u ζ) (frame u ζ x) = frame u ζ (RationalHodge.conjugate (M).full x) :=
  RationalHodge.natural _ (P.lattice.full _) _ (fun _ b => ⟨1,by decide,by
    rw [one_smul];exact (integrals u σ _).mpr b⟩) x

theorem projection (A : Submodule ℂ (Vec u.r)) (s' : (MixedSubobjects.ofMixed M).Sub A) :
    MonodromyHom.Stable (Z.layer A) (T.n i) (fun j => (C).P j Complex.I) := by
  rintro j hj _ ⟨x,⟨hx,ax⟩,rfl⟩
  let p := T.a i+j
  have t : level T i p=j := by unfold level SchmidPure.level p;omega
  have b : x∈(M).W (k i) := by rw [upper_eq T h u U];exact hx
  obtain ⟨_,ac,d',ad,eq⟩ := Submodule.mem_sup.mp ((s' (k i)).spans false p ⟨ax,b⟩)
  obtain ⟨w,aw,y,ay,rfl⟩ := Submodule.mem_sup.mp ac
  have a₁ : w∈high T D u.C u.A u.Y U i := by rw [←upper_eq T h u U];exact aw.2.2
  have a₂ : y∈high T D u.C u.A u.Y U i := by rw [←upper_eq T h u U];exact ay.2.2
  have a₃ : d'∈low T D u.C u.A u.Y U i := by rw [←lower_eq T h u U];exact ad.2
  have f := SchmidGeometric.fixed T D h u.C u.A u.Y U i Z p Hodge.i_upper w a₁ aw.1
  have r' : MixedStrictness.starV P (domain u ζ) (frame u ζ y)∈T.G (k i+1-p) (domain u ζ) := by
    rw [commute T h u (he:=he)];exact ay.1
  have f' := SchmidGeometric.zero T D h u.C u.A u.Y U i Z p Hodge.i_upper y a₂ r'
  rw [t] at f f'
  change (C).P j Complex.I *ᵥ Z.q x ∈ Z.layer A
  rw [←eq,map_add,map_add,Z.kills a₃,add_zero,mulVec_add,f,f',add_zero]
  exact ⟨w,⟨a₁,aw.2.1⟩,rfl⟩


end SharpPeriods.SaitoDetection
