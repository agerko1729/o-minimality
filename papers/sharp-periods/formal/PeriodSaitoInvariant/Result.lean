module

public import PeriodSaitoInvariant.Filtration
public import PeriodSaitoInvariant.Strict

@[expose] public section

/-!
# The Hodge and weight filtrations of the intermediate and open direct images agree by restriction
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} [NeZero e] {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
local notation "π₀" => part (AdmissibleBetti.TC P (loop D C G Y a ha))
local notation "g₀" => H D C G Y z
open BoundaryV (induced forward)
open BoundaryFiltered (fromVanishing intoBetti)
open KashiwaraDisc (point Limit centers)
open KashiwaraGlue (openStar)
open SaitoCurve (star middle)
local notation "γ" => loop D C G Y a ha
local notation "A" => BoundaryMixed.matrix D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "R" => AdmissibleBetti.TC P γ
local notation "N" => AdmissibleBetti.NC P γ
local notation "I₁" => fixed R
local notation "U" => KashiwaraWeights.steps (weights T (point D C G Y z)) (centers k)
local notation "L" => SaitoCurve.W T D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "M" => SaitoCurve.M T D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G)) (0+1)
local notation "s" => BoundaryNearby.regular D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
open scoped CurveTest CurveTest.DiscGerm
variable (u : BoundaryV.Gr (BoundaryMixed.matrix D C G.toGerm.germ) (0+1) ≃ₗ[ℂ] ↥(BoundaryCycles.nearby D C G Y a ha (0+1)))
  (v : BoundaryFiltered.Identifies T D h C G Y Q a ha u)
  (Z : Mixed (P.lattice.carrier (point D C G Y z))) (w : Limit T D C G Y Q a ha Z)
local notation "j" => intoBetti D C G Y a ha u
local notation "J" => fromVanishing D C G Y a ha u

open BoundaryMinimal (grade)
open BoundaryFiltered (graded term)
open BoundaryV (V higher)
local notation "B" => RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G)
local notation "f" => BoundaryFiltered.hodge T D h C B
def Agrees := ∀ i,term f (higher A 0) i=term f (V A 0) i⊓BoundaryMinimal.middle A

include v w in
theorem agrees : Agrees T D h C G := by
  apply strict_of_zero s f
  intro i x hx
  have x' : J x∈(graded 0 f (V A 0) i).map J := ⟨_,hx.1,rfl⟩
  have y : J x∈(grade A 0 (BoundaryMinimal.middle A)).map J := ⟨_,hx.2,rfl⟩
  rw [direct_F T D h C G Y Q a ha u v Z w] at x'
  rw [v.2.2.1,range_log T D h C G Y Q a ha Z w] at y
  have y' : J x∈(graded 0 f (higher A 0) i).map J := by
    rw [image_F T D h C G Y Q a ha u v Z w]
    exact ⟨x'.1,x'.2,y.2⟩
  obtain ⟨t,q,r⟩ := y'
  exact (v.2.1 r) ▸ q

structure Comparison : Prop where
  arrow : BoundaryFiltered.Identifies T D h C G Y Q a ha u
  star : ∀ i,(grade A 0 (SaitoCurve.star T D C B i)).map J=I₁⊓openStar N U Z.W i
  image : ∀ i,(grade A 0 (SaitoCurve.middle T D C B i)).map J=I₁⊓(openStar N U Z.W i⊓(N).range)
  direct : ∀ i p,(grade A 0 (term f (V A 0) p⊓SaitoCurve.star T D C B i)).map J=Z.F p⊓(I₁⊓openStar N U Z.W i)
  strict : ∀ i p,(grade A 0 (term f (higher A 0) p⊓SaitoCurve.middle T D C B i)).map J=
    Z.F p⊓(I₁⊓(openStar N U Z.W i⊓(N).range))

def Full := SaitoNearby.Gluing T D C G Y Q a ha Z ∧ Original Z γ (weights T) (centers k) ∧
  SaitoCurve.Open T D h C B (SaitoCurve.star T D C B) ∧ SaitoCurve.Image T D h C B (SaitoCurve.middle T D C B) ∧
  Agrees T D h C G ∧ ∃ i,Comparison T D h C G Y Q a ha i Z

include w in
theorem full (t : BoundaryNearby.Passes T D C B) : Full T D h C G Y Q a ha Z := by
  obtain ⟨i,g⟩ := BoundaryFiltered.betti T D h C G Y Q a ha
  exact ⟨SaitoNearby.canonical T D h C G Y Q a ha w,mixed T D h C G Y Q a ha w,
    (SaitoCurve.open_iff T D h C B _).mpr ⟨t,rfl⟩,(SaitoCurve.image_iff T D h C B _).mpr ⟨t,rfl⟩,
    agrees T D h C G Y Q a ha i g Z w,i,g,direct_weights T D h C G Y Q a ha i g Z w t,
    image_weights T D h C G Y Q a ha i g Z w t,direct_joint T D h C G Y Q a ha i g Z w t,
    image_joint T D h C G Y Q a ha i g Z w t⟩


end SharpPeriods.SaitoInvariant
