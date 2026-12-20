module

public import PeriodSaitoSubvariation.Limit

@[expose] public section

/-!
# Strict comparison on a common cover, including arbitrary rational subquotient morphisms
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


open SaitoExact (Result)
include h g t w in
theorem result : Result A L₁ L₂ := by
  let _ := (H₁ z).finiteDimensional
  let _ := (H₂ z).finiteDimensional
  exact SaitoExact.verified A L₁ L₂ (acts f T R h g u v t U Y a ha w)

variable {b : ℝ} (x : C(punctured b,Schemes.Point S))
def Transfers :=
  (Into f → BoundaryMixed.Passes R E x → BoundaryMixed.Passes T D x) ∧
  (f.Onto → BoundaryMixed.Passes T D x → BoundaryMixed.Passes R E x)

include h g t w U Y a ha in
theorem transfer (i : Near x u.C.U u.A.toGerm) (k' : Near x v.C.U v.A.toGerm) :
    Transfers (D:=D) (E:=E) f T R x := by
  have d' := result f T R h g u v t U Y a ha w
  have s' := SaitoDegree.criterion T D h u.C u.A u.Y U a ha x i
  have r := SaitoDegree.criterion R E g v.C v.A v.Y Y a ha x k'
  have y := identical f T R (identifies f u v t (show 0<z.im from a.source ▸ ha 0)) w
  constructor
  · intro j' p
    obtain ⟨Z,q⟩ := r.mp p
    obtain ⟨I,v',_⟩ := d'.sub (y.2.2.1.mp (j' _)) _ q
    exact s'.mpr ⟨I,v'.1⟩
  intro j' p
  obtain ⟨Z,q⟩ := s'.mp p
  obtain ⟨I,v',_⟩ := d'.factor (y.2.2.2.mp (j' _)) _ q
  exact r.mpr ⟨I,v'.1⟩


end SharpPeriods.SaitoSubvariation
