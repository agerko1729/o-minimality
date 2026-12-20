module

public import PeriodSaitoDetection.Arrow
public import PeriodMonodromyHom

@[expose] public section

/-!
# Unipotence of the action in horizontal coordinates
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
theorem reverse {r : ℕ} (N : Mat r) (w) : power N w * power N (-w)=1 := by
  simpa only [neg_neg] using BoundaryDisc.power_neg N (-w)

def rows {r : ℕ} (N : Mat r) (w : ℂ) : Vec r ≃ₗ[ℂ] Vec r where
  toLinearMap := (power N w).vecMulLinear
  invFun x := x ᵥ* power N (-w)
  left_inv x := by change (x ᵥ* power N w) ᵥ* power N (-w)=x; rw [vecMul_vecMul,reverse,vecMul_one]
  right_inv x := by change (x ᵥ* power N (-w)) ᵥ* power N w=x; rw [vecMul_vecMul,BoundaryDisc.power_neg,vecMul_one]

def columns {r : ℕ} (N : Mat r) (w : ℂ) : Vec r ≃ₗ[ℂ] Vec r where
  toLinearMap := (power N w).mulVecLin
  invFun x := power N (-w) *ᵥ x
  left_inv x := by change power N (-w) *ᵥ power N w *ᵥ x=x; rw [mulVec_mulVec,BoundaryDisc.power_neg,one_mulVec]
  right_inv x := by change power N w *ᵥ power N (-w) *ᵥ x=x; rw [mulVec_mulVec,reverse,one_mulVec]

abbrev deck := rows U.B turn
theorem deck_eq : (deck u U).toLinearMap=(u.Y.M ^ e).vecMulLinear := by
  change (power U.B turn).vecMulLinear=_
  rw [U.deck];rfl

theorem nil : IsNilpotent ((deck u U).toLinearMap-1) := by
  rw [deck_eq,←BoundaryTransport.vec_pow]
  exact ⟨_,BoundaryTransport.vec_nil _ (BoundaryTransport.ramified D u.C u.A u.Y U)⟩

def ordinary (z : ℂ) (s : z∈Hodge.upper) : Mixed (lattice u) :=
  DeligneTransport.identify (frame u z) (SaitoSplit.stalk T D h (domain u z)) (integrals u s)

theorem weight (t : z∈Hodge.upper) : (ordinary T h u z t).W=center T u U := by
  funext n
  ext x
  exact match_weight T h u U t n x

theorem hodge_eq (t : z∈Hodge.upper) : (ordinary T h u z t).F=filtration T u z := rfl


end SharpPeriods.SaitoDetection
