module

public import PeriodSaitoDegree.Theorem
public import PeriodBoundaryProjection.Limits

@[expose] public section

/-!
# Morphism of geometric variations with possibly different weight indices
-/

noncomputable section

namespace SharpPeriods.SaitoSubvariation

open Set Function Filter AlgebraicGeometry GeometricPeriods DeligneGeometry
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
  (f : Map P Q) (T : MixedFlags.System P l k) (R : MixedFlags.System Q m j)
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization Q s}
  (h : MixedFlags.Accepted T D) (g : MixedFlags.Accepted R E)
  {c : ℝ} (u : Frame D c) (v : Frame E c) {B : MatrixOf u v} (t : f.Connects u v B)
  {e : ℕ} {he : 0<e} (U : u.Chart he {0}) (Y : v.Chart he {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
local notation "ξ" => point D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "η" => point E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)
local notation "H₁" => H D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "H₂" => H E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)


structure Maps : Prop where
  rational : ∀ x,SaitoExact.RationalMap (f.field x) (P.lattice.carrier x) (Q.lattice.carrier x)
  weight : ∀ x k',MapsTo (f.field x) (original T x k') (original R x k')
  hodge : ∀ x p,MapsTo (f.field x) (T.G p x) (R.G p x)

def Into := ∀ x,Injective (f.field x)
def linear (B : MatrixOf u v) (z : ℂ) : V P (ξ z) →ₗ[ℂ] V Q (η z) :=
  (H₂ z).toLinearMap.comp (B.comp (H₁ z).symm.toLinearMap)

theorem at_frame (B : MatrixOf u v) (z : ℂ) (x : Hodge.Vec u.r) :
    linear u v B z (H₁ z x)=H₂ z (B x) := by simp [linear]

def Identifies (x y : Schemes.Point S) (b : V P x →ₗ[ℂ] V Q y) := x=y ∧ ∀ w,HEq (b w) (f.field x w)

include t in
theorem identifies (q : 0<z.im) : Identifies f (ξ z) (η z) (linear u v B z) := by
  refine ⟨t.1 z q,fun w => ?_⟩
  obtain ⟨x,rfl⟩ := (H₁ z).surjective w
  rw [at_frame]
  exact t.2 z q x

variable {x y : Schemes.Point S} {b : V P x →ₗ[ℂ] V Q y}
theorem identical (i : Identifies f x y b) (s' : Maps f T R) :
    SaitoExact.RationalMap b (P.lattice.carrier x) (Q.lattice.carrier y) ∧
    (∀ w,MapsTo b (original T x w) (original R y w)) ∧
    (Injective (f.field x) ↔ Injective b) ∧ (Surjective (f.field x) ↔ Surjective b) := by
  obtain ⟨rfl,o⟩ := i
  rw [show b=f.field x from LinearMap.ext (fun w => eq_of_heq (o w))]
  exact ⟨s'.rational x,s'.weight x,Iff.rfl,Iff.rfl⟩


end SharpPeriods.SaitoSubvariation
