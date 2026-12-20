module

public import PeriodKashiwaraRank.Symmetry

@[expose] public section

/-!
# A graded-opposed relative limit implies both conditions of admissibility
-/

noncomputable section

namespace SharpPeriods.KashiwaraRank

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



include h
theorem weight (v : 0<z.im) (i : Fin (l+1)) :
    (centralW T D C G Y Q i).map (H D C G Y z).toLinearMap=weights T (point D C G Y z) i := by
  ext x
  obtain ⟨y,rfl⟩ := (H D C G Y z).surjective x
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  exact (BoundaryTransport.fibers D C G Y T h Q v i y).symm

theorem balanced (b : AdmissibleBetti.C2 (loop D C G Y a ha) (weights T) (centers k))
    (v : Graded T D h C G Y Q a ha) : Symmetry T D C G Y Q := by
  let x := point D C G Y z
  have := MixedFlags.finite P x
  let w := BoundaryMixed.admissibleWeights T h
  let r := ((AdmissibleBetti.result w (KashiwaraDisc.conclusion D C G Y a ha)).solution _).mpr ⟨b,rfl⟩
  have q (i) := (RationalHodge.rational_iff _ _).mpr (w.defined x i)
  have t := KashiwaraBetti.horizontal _ (KashiwaraDisc.down T D h C G Y Q z)
    (KashiwaraDisc.transverse T D h C G Y Q a ha)
  intro i
  apply (transport _ _ _ (H D C G Y z) _).mp
  have vz : 0<z.im := a.source ▸ ha 0
  rw [weight T D h C G Y Q vz,weight T D h C G Y Q vz]
  exact KashiwaraNumbers.balanced ⟨w.first x,w.last x,w.increases x,w.centers,r.stable⟩ r (P.lattice.full x)
    _ _ q t v i
open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S)) (hg : Near g C.U G.toGerm)

include hg
theorem admissible (v : ∃ Z,Limit T D C G Y Q a ha Z) : BoundaryMixed.Passes T D g := by
  have w := BoundaryMixed.admissibleWeights T h
  have b := AdmissibleBetti.result w (KashiwaraDisc.conclusion D C G Y a ha)
  obtain ⟨Y',t'⟩ := v
  have p : ∃! Z,Limit T D C G Y Q a ha Z := ⟨Y',t',fun _ u => KashiwaraBetti.unique b _ u t'⟩
  have q := (KashiwaraDisc.limit_result T D h C G Y Q a ha).1.mp p
  have n := no_jump T D h C G Y Q (balanced T D h C G Y Q a ha q.1 q.2)
  exact ((KashiwaraDisc.both T D h C G Y Q a ha g hg).mpr ⟨n,p⟩).1

theorem criterion :
    (∃! Z,Limit T D C G Y Q a ha Z) ↔ BoundaryMixed.Passes T D g ∧ Graded T D h C G Y Q a ha :=
  ⟨fun e => ⟨admissible T D h C G Y Q a ha g hg e.exists,
    ((KashiwaraDisc.criterion T D h C G Y Q a ha g hg).mp e).2⟩,
   fun v => (KashiwaraDisc.criterion T D h C G Y Q a ha g hg).mpr ⟨v.1.2,v.2⟩⟩


end SharpPeriods.KashiwaraRank
