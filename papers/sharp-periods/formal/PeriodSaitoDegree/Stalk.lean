module

public import PeriodSaitoDegree.Central

@[expose] public section

/-!
# Encoding the specialized Hodge and weight filtrations of an arbitrary accepted pair
-/

noncomputable section

namespace SharpPeriods.SaitoDegree

open Set Function Filter AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm
open FiltrationDegree (rank reverse reverse_bounded)
open KashiwaraWeights (Chain steps)
open KashiwaraRank (varies variesW central centralW)
local notation "ξ" => point D C G Y z
local notation "γ" => loop D C G Y a ha
local notation "V" => H D C G Y z


def original (x : Schemes.Point S) := steps (weights T x) (centers k)

include h in
theorem chain (x : Schemes.Point S) : Chain (weights T x) (centers k) :=
  let w := BoundaryMixed.admissibleWeights T h
  ⟨w.first x,w.last x,w.increases x,SaitoNearby.strict_centers T⟩

include h in
theorem defined (x : Schemes.Point S) (i : ℤ) :
    RationalHodge.Rational (P.lattice.carrier x) (original T x i) := by
  obtain ⟨j,t⟩ := (chain T D h x).at_step i
  rw [original,t,RationalHodge.rational_iff]
  exact (BoundaryMixed.admissibleWeights T h).defined x j

include h in
theorem stalk_degree (p : 0<z.im) :
    FiltrationDegree.weight (original T ξ) ⊤+2*FiltrationDegree.weight (reverse (F T D C G Y Q z)) ⊤=0 := by
  have t := central_degree T D h C G Y Q
  have m := transfer V (original T ξ)
    (transfer_steps (c:=centers k) (V).toLinearMap (weights T ξ) (KashiwaraRank.weight T D h C G Y Q p))
  have n := transfer (W:=reverse (central T D C G Y Q)) V (reverse (F T D C G Y Q z)) (fun _ => rfl)
  rwa [m,n] at t

def data : SaitoExact.Data (P.lattice.carrier ξ) where
  full := P.lattice.full ξ
  W := original T ξ
  F := F T D C G Y Q z
  N := AdmissibleBetti.NC P γ
  bounded := (chain T D h ξ).bounded
  defined := defined T D h ξ
  reverse := reverse_bounded _ (KashiwaraDisc.down T D h C G Y Q z) (KashiwaraDisc.ends T D h C G Y Q z)
  balance := stalk_degree T D h C G Y Q (a.source ▸ ha 0)

theorem identifies (Z : Mixed (P.lattice.carrier ξ)) :
    SaitoExact.Limit (data T D h C G Y Q a ha) Z ↔ Limit T D C G Y Q a ha Z := by
  have t := chain T D h ξ
  constructor
  · intro u
    refine ⟨u.hodge,t.reverse u.relative,fun j => ?_⟩
    cases j using Fin.cases with
    | zero => rw [t.first];exact (MixedSubobjects.ofMixed Z).bot
    | succ i => rw [←t.exact_step];exact u.steps _
  intro u
  refine ⟨u.1,t.forward u.2.1,fun j => ?_⟩
  obtain ⟨i,g⟩ := t.at_step j
  change (MixedSubobjects.ofMixed Z).Sub (original T ξ j)
  rw [original,g];exact u.2.2 i


end SharpPeriods.SaitoDegree
