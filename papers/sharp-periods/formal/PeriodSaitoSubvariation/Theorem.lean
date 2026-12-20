module

public import PeriodSaitoSubvariation.Disc
public import PeriodSaitoSubvariation.Dual

@[expose] public section

/-!
# Boundary admissibility passes to flat subvariations and quotients on arbitrary pairs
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
variable (w : Maps f T R)
local notation "P₁" => F T D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u) U z
local notation "P₂" => F R E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v) Y z
local notation "L₁" => data T D h (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u) U a ha
local notation "L₂" => data R E g (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v) Y a ha
local notation "A" => linear u v B z


structure Result : Prop where
  limits : ∀ {c : ℝ} (u : Frame D c) (v : Frame E c) (B : MatrixOf u v),f.Connects u v B →
    ∀ {e : ℕ} {he : 0<e} (U : u.Chart he {0}) (Y : v.Chart he {0}) {z : ℂ} (a : Path z (z+1)) (ha : upper a),
      SaitoExact.Result (linear u v B z) (data T D h u.C u.A u.Y U a ha) (data R E g v.C v.A v.Y Y a ha)
  disc : ∀ {b : ℝ} (x : C(punctured b,Schemes.Point S)),Meromorphic x → Transfers (D:=D) (E:=E) f T R x
  all : Both (D:=D) (E:=E) f T R

structure Claims : Prop where
  flat : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} (b : Family P Q),
    Flat b ↔ ∃ f:Map P Q,f.field=b
  exact : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {l m : ℕ} {k j : ℕ → ℤ} {d s : ℤ}
    (f : Map P Q) (T : MixedFlags.System P l k) (R : MixedFlags.System Q m j)
    {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization Q s}
    (h : MixedFlags.Accepted T D) (g : MixedFlags.Accepted R E),Maps f T R → Result f T R h g

theorem verified : Claims where
  flat b := ⟨fun p => ⟨arrow b p,field b p⟩,fun ⟨q,r⟩ => r ▸ q.move⟩
  exact f T R _ _ h g w :=
    ⟨fun u v _ t _ _ U Y _ a ha => result f T R h g u v t U Y a ha w,disc f T R h g w,both f T R h g w⟩


end SharpPeriods.SaitoSubvariation
