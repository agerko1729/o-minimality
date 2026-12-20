module

public import PeriodSaitoInvariant.Result

@[expose] public section

/-!
# Saito's two disc conditions and strict filtered extensions on the original local system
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


open RelativeBetti.Monodromy (punctured)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S))

theorem criterion (n : Near g C.U G.toGerm) :
    BoundaryMixed.Passes T D g ↔ ∃! Z,Full T D h C G Y Q a ha Z := by
  have r := SchmidDisc.result T D h C G Y Q a ha g n
  constructor
  · intro j
    obtain ⟨Z,v,u⟩ := r.unique.mp j
    obtain ⟨x,y⟩ := BoundaryNearby.disc T D h C G.toGerm g n
    exact ⟨Z,full T D h C G Y Q a ha Z v ⟨x.mp j.1,y.mp j.2⟩,fun _ t => u _ t.1.1⟩
  rintro ⟨Z,v,_⟩
  exact r.exists_iff.mpr ⟨Z,v.1.1⟩

def Every := ∀ (c' : ℝ) (u : BoundaryInvariance.Frame D c'),
  Near g u.C.U u.A.toGerm → ∀ (t : ℕ) (ht : 0<t) (J : u.Chart ht {0})
    (z : ℂ) (q : Path z (z+1)) (hq : upper q),∃! Z,Full T D h u.C u.A u.Y J q hq Z

theorem every (n : Meromorphic g) : BoundaryMixed.Passes T D g ↔ Every T D h g := by
  constructor
  · intro v c' u r t ht J z q hq
    let _ : NeZero t := ⟨ht.ne'⟩
    exact (criterion T D h u.C u.A u.Y J q hq g r).mp v
  intro t
  apply (SchmidDisc.charts T D h g n).2.mpr
  intro c' u r i j J z q hq
  let _ : NeZero i := ⟨j.ne'⟩
  exact (SchmidDisc.criterion T D h u.C u.A u.Y J q hq g r).mp
    ((criterion T D h u.C u.A u.Y J q hq g r).mpr (t _ u r i j J z q hq))

structure Claims : Prop where
  strict : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
    (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
    {e : ℕ} [NeZero e] {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
    {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
    Near g C.U G.toGerm → (BoundaryMixed.Passes T D g ↔ ∃! Z,Full T D h C G Y Q a ha Z)
  global : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D),
    BoundaryMixed.Both T D ↔ ∀ (b : ℝ) (g : C(punctured b,Schemes.Point S)),Meromorphic g → Every T D h g

theorem verified : Claims := ⟨@criterion,fun T D h =>
  ⟨fun v b g n => (every T D h g n).mp (v b g n),fun v b g n => (every T D h g n).mpr (v b g n)⟩⟩


end SharpPeriods.SaitoInvariant
