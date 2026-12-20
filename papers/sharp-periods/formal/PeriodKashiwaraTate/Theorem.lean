module

public import PeriodKashiwaraTate.Limit

@[expose] public section

/-!
# Admissibility and existence of the mixed Hodge limit are equivalent for Tate systems
-/

noncomputable section

namespace SharpPeriods.KashiwaraTate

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
open KashiwaraRank (central centralW varies variesW)


open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S)) (hg : Near g C.U G.toGerm)

structure Result : Prop where
  monodromy : BoundaryMixed.C2 T g
  criterion : BoundaryMixed.Passes T D g ↔ ∃! Z,Limit T D C G Y Q a ha Z
  filtration : BoundaryMixed.Passes T D g ↔ SimpleLimit T D C G Y Q z
  weight : ∀ Z,Limit T D C G Y Q a ha Z →
    Z.W=AdmissibleGraded.level (weights T (point D C G Y z)) (centers k)
  strict : KashiwaraBetti.Result (F T D C G Y Q z) (KashiwaraDisc.down T D h C G Y Q z)
    (loop D C G Y a ha) (weights T) (centers k)

theorem result (t : Tate T) (hg : Near g C.U G.toGerm) : Result T D h C G Y Q a ha g := by
  have m := monodromy T D h t (KashiwaraDisc.conclusion D C G Y a ha)
  have v := (BoundaryTransport.all D C G Y T h Q g hg).1.trans (KashiwaraDisc.relative T D h C G Y Q a ha)
  have b : BoundaryMixed.Passes T D g ↔ BoundaryMixed.NoJump T D C G.toGerm Q := by
    rw [BoundaryMixed.Passes,and_iff_left (v.mpr m.1),BoundaryInvariance.local_test T h h C _ g hg,
      BoundaryMixed.unipotent _ _ _ _ h Q,BoundaryMixed.rank_iff _ _ _ _ _ h]
  have u := b.trans (numerical T D h C G Y Q a ha t).symm
  have r := KashiwaraDisc.limit_result T D h C G Y Q a ha
  exact ⟨v.mpr m.1,u,⟨fun c => simple_limit T D h C G Y Q t (a.source ▸ ha 0) (b.mp c),
    fun c => u.mpr (r.1.mpr ⟨m.1,graded T D h C G Y Q a ha t c⟩)⟩,fun Z v => ((r.2 Z v).1).trans m.2.2,r⟩

def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
  Tate T → Near g C.U G.toGerm → Result T D h C G Y Q a ha g

theorem verified : Claims := @result


end SharpPeriods.KashiwaraTate
