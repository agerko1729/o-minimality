module

public import PeriodSaitoDetection.Limit

@[expose] public section

/-!
# Subobjects and quotients can be detected independently on each disc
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

local notation "P₁" => F T D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u) U z
local notation "P₂" => F R E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v) Y z
local notation "L₁" => data T D h (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u) U a ha
local notation "L₂" => data R E g (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v) Y a ha
local notation "A" => linear u v B z



def Rank {I J : Type} (b : Bool) (f : I → J) := if b then Injective f else Surjective f
def Implies (b : Bool) (L N : Prop) := if b then (N → L) else (L → N)

theorem equivalent (b) (w : ℂ) : Rank b B ↔ Rank b (linear u v B w) := by
  have j (x) := at_frame u v B w x
  cases b
  · constructor
    · intro s x
      obtain ⟨y,rfl⟩ := (H₂ w).surjective x
      obtain ⟨z,rfl⟩ := s y
      exact ⟨_,j z⟩
    intro s x
    obtain ⟨y,t⟩ := s (H₂ w x)
    obtain ⟨z,rfl⟩ := (H₁ w).surjective y
    exact ⟨z,(H₂ w).injective ((j z).symm.trans t)⟩
  constructor
  · intro i x y t
    obtain ⟨x,rfl⟩ := (H₁ w).surjective x
    obtain ⟨y,rfl⟩ := (H₁ w).surjective y
    exact congrArg _ (i ((H₂ w).injective ((j x).symm.trans (t.trans (j y)))))
  intro i x y t
  exact (H₁ w).injective (i ((j x).trans ((congrArg (H₂ w) t).trans (j y).symm)))

variable {r : ℝ} (x : C(punctured r,Schemes.Point S))
include h g a ha in
theorem transfer (q : Near x u.C.U u.A.toGerm) (q' : Near x v.C.U v.A.toGerm)
    (t : Constant T R u v B U Y) (n : Inter B U.B Y.B) (b : Bool) (c' : Rank b B) :
    Implies b (BoundaryMixed.Passes T D x) (BoundaryMixed.Passes R E x) := by
  let _ := (H₁ z).finiteDimensional
  let _ := (H₂ z).finiteDimensional
  have d' := SaitoExact.verified A L₁ L₂ (acts T R h g u v B U Y a ha t n)
  have s' := SaitoDegree.criterion T D h u.C u.A u.Y U a ha x q
  have r' := SaitoDegree.criterion R E g v.C v.A v.Y Y a ha x q'
  have w := (equivalent u v B b z).mp c'
  cases b
  · intro p
    obtain ⟨Z,j'⟩ := s'.mp p
    obtain ⟨I,v',_⟩ := d'.factor w _ j'
    exact r'.mpr ⟨I,v'.1⟩
  intro p
  obtain ⟨Z,j'⟩ := r'.mp p
  obtain ⟨I,v',_⟩ := d'.sub w _ j'
  exact s'.mpr ⟨I,v'.1⟩


end SharpPeriods.SaitoDetection
