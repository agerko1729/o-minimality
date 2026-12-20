module

public import PeriodSaitoSplit.Extension

@[expose] public section

/-!
# Both boundary tests on every meromorphic disc follow from unique rational splittings
-/

noncomputable section

namespace SharpPeriods.SaitoSplit

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods
open BoundaryTransport (Tube H W loop)
open BoundaryMixed (weights limit Solution)
open Hodge (Vec)
open MixedComparison (V)
open KashiwaraDisc (point)
open RelativeBetti.Monodromy (upper)
open WeightRetractions (Bundle Preserves Retracts)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)

open BoundaryTransport (flatSpace)
open RationalHodge (Agrees)
local notation "ξ" => point D C G Y
local notation "E" => H D C G Y
local notation "L" => W D C G Y T Q
include h
theorem chain : AdmissibleWeights.Chain Q.B.vecMulLinear L (fun i => k i.val) := by
  let A := weights T (ξ Complex.I)
  have t (j) : L j=(A j).comap (E Complex.I).toLinearMap := by
    ext x
    exact (BoundaryTransport.fibers D C G Y T h Q Hodge.i_upper j x).symm
  have w := BoundaryMixed.admissibleWeights T h
  refine ⟨?_,?_,?_,w.centers,SchmidGeometric.stable T D h C G Y Q⟩
  · rw [t,show A 0=⊥ from w.first _];simp
  · rw [t,show A (Fin.last _)=⊤ from w.last _,Submodule.comap_top]
  intro j k' a
  rw [t,t]
  exact Submodule.comap_mono (w.increases _ a)

variable (s : ∀i,Split T i)
include s
theorem relative : ∃ M,BoundaryTransport.R D C G Y T Q M := by
  have nil : IsNilpotent Q.B.vecMulLinear := by
    obtain ⟨n,j⟩ := Q.labels.nil
    refine ⟨n,?_⟩
    rw [BoundaryTransport.vec_pow,j];ext; simp
  apply WeightRetractions.relative (chain T D h C G Y Q) nil
  intro i
  obtain ⟨f,u,_⟩ := horizontal T D h C G Y Q i.castSucc (s _)
  exact ⟨f,(u ⟨Complex.I,Hodge.i_upper⟩).1,LinearMap.ext (residue T D h C G Y Q (s _) f u)⟩

theorem both : BoundaryMixed.Both T D := by
  intro b g m
  obtain ⟨c,u,v,⟨J⟩⟩ := (BoundaryInvariance.exists_chart (D:=D) g m).exists
  have r := ((BoundaryInvariance.local_test T h h u.C u.A.toGerm g v).trans
    (BoundaryMixed.unipotent T D u.C _ h J)).trans (BoundaryMixed.rank_iff _ _ _ _ _ h)
  exact ⟨r.mpr (fun i p => rank T D h u.C u.A u.Y J (s i) p),
    (BoundaryTransport.all D u.C u.A u.Y T h J g v).1.mpr (relative T D h u.C u.A u.Y J s)⟩


end SharpPeriods.SaitoSplit
