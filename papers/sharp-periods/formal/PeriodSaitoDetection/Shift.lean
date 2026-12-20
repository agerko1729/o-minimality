module

public import PeriodSaitoDetection.Deck

@[expose] public section

/-!
# Simultaneous deck transformation preserves horizontal morphisms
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
theorem prop {x y : Schemes.Point S} (s : x=y) {p : V P x} {q : V P y}
    (r : HEq p q) (F : ∀x,Set (V P x)) : p∈F x ↔ q∈F y := by
  subst y
  rw [eq_of_heq r]

theorem along (b : z∈Hodge.upper) (F : ∀x,Set (V P x)) (A A' : Set (Vec u.r))
    (x : Agrees (frame u z) A (F (domain u z))) (y : Agrees (frame u (z+e)) A' (F (domain u (z+e)))) :
    Agrees (deck u U) A A' := by
  obtain ⟨k,w⟩ := SchmidFrames.step (flat D u.C u.A u.Y) b e
  have s (a : Vec u.r) : HEq (frame u (z+e) (deck u U a)) (frame u z a) := by
    have j : deck u U a=(u.Y.Mᵀ)^e *ᵥ a := by
      rw [←transpose_pow,mulVec_transpose]
      exact LinearMap.congr_fun (deck_eq u U) a
    rw [j];exact w a
  exact fun a => (y _).symm.trans ((prop k (s a) F).trans (x _))

theorem preserves : Agrees (deck u U) (lattice u) (lattice u) :=
  along u U Hodge.i_upper P.lattice.carrier _ _ (integrals u Hodge.i_upper) (integrals u (SchmidFrames.plus Hodge.i_upper e))

include h in
theorem weights (p : ℤ) : Agrees (deck u U) (center T u U p) (center T u U p) :=
  along u U Hodge.i_upper (fun x => original T x p) _ _
    (match_weight T h u U Hodge.i_upper p) (match_weight T h u U (SchmidFrames.plus Hodge.i_upper e) p)

theorem moved (p : ℤ) (t : z∈Hodge.upper) :
    Agrees (deck u U) (filtration T u z p) (filtration T u (z+e) p) :=
  along u U t (fun x => T.G p x) _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)


end SharpPeriods.SaitoDetection
