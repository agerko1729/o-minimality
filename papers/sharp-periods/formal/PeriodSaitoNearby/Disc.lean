module

public import PeriodSaitoNearby.Stalk
public import PeriodSchmidDisc.Theorem

@[expose] public section

/-!
# The canonical gluing theorem on every unipotent reduction
-/

noncomputable section

namespace SharpPeriods.SaitoNearby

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
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)


open KashiwaraDisc (Limit centers)
open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S))

include T in
theorem strict_centers : StrictMono (centers (l:=l) k) := by
  cases l with
  | zero => intro i;exact Fin.elim0 i
  | succ l =>
    apply Fin.strictMono_iff_lt_succ.mpr
    exact fun i => T.increasing i.val (Nat.succ_lt_succ i.isLt)

/-- The vanishing data here are taken after the finite unipotent cover.
The logarithm is normalized per positive turn of the original disc. -/
def Gluing (Z : Mixed (P.lattice.carrier ((BoundaryTransport.pull D C G Y).p z))) :=
  Limit T D C G Y Q a ha Z ∧ Stalk (loop D C G Y a ha) (weights T) (centers k) Z

include h in
theorem canonical {Z : Mixed (P.lattice.carrier ((BoundaryTransport.pull D C G Y).p z))}
    (v : Limit T D C G Y Q a ha Z) : Gluing T D C G Y Q a ha Z :=
  ⟨v,stalk (BoundaryMixed.admissibleWeights T h) (strict_centers T) (KashiwaraDisc.conclusion D C G Y a ha)
    (KashiwaraDisc.transverse T D h C G Y Q a ha) v⟩

include h in
theorem criterion (v : Near g C.U G.toGerm) :
    BoundaryMixed.Passes T D g ↔ ∃! Z,Gluing T D C G Y Q a ha Z := by
  have q := SchmidDisc.result T D h C G Y Q a ha g v
  constructor
  · intro p
    obtain ⟨Z,t,u⟩ := q.unique.mp p
    exact ⟨Z,canonical T D h C G Y Q a ha t,fun _ w => u _ w.1⟩
  rintro ⟨Z,t,_⟩
  exact q.exists_iff.mpr ⟨Z,t.1⟩


end SharpPeriods.SaitoNearby
