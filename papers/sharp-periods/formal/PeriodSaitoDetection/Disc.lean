module

public import PeriodSaitoDetection.Rigidity

@[expose] public section

/-!
# Transferring both boundary tests by fiberwise Hodge subobjects or quotients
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


variable {b : Bool} (p : Pointwise T R b)
include h g p
theorem disc {r : ℝ} (x : C(punctured r,Schemes.Point S)) (n : Meromorphic x) :
    Implies b (BoundaryMixed.Passes T D x) (BoundaryMixed.Passes R E x) := by
  obtain ⟨c',u',v',q,r',s'⟩ := SaitoSubvariation.common (D:=D) (E:=E) x n
  obtain ⟨e',he',⟨U'⟩,⟨Y'⟩⟩ := BoundaryProjection.Map.common u' v'
  obtain ⟨f,⟨t,m⟩,w⟩ := comparison T R h g u' v' U' Y' s' p
  let a : Path Complex.I (Complex.I+1) :=
    { toFun := fun t => Complex.I+(t.val:ℂ)
      continuous_toFun := continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)
      source' := by simp
      target' := by simp }
  have ha : upper a := by intro j;change 0<(Complex.I+(j.val:ℂ)).im;simp
  exact transfer T R h g u' v' f U' Y' a ha x q r' t m b w

theorem both : Implies b (BoundaryMixed.Both T D) (BoundaryMixed.Both R E) := by
  cases b
  · exact fun t _ y n => disc T R h g p y n (t _ y n)
  exact fun t _ y n => disc T R h g p y n (t _ y n)


end SharpPeriods.SaitoDetection
