module

public import PeriodWeightRetractions
public import PeriodSaitoDegree

@[expose] public section

/-!
# Opposition on the intrinsic integer-indexed weight grades of any accepted system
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

open DeligneGeometry (Mixed Opposed)
open SchmidGeometric (algebraic)
open SaitoDegree (original)
open KashiwaraDisc (centers)
variable (x : Schemes.Point S)
local notation "J" => algebraic T D h
local notation "A" => MixedStrictness.System.opposed (PerverseMorphisms.Flags.system J) x
abbrev hodge (p : ℤ) := T.G p x
include h in
theorem decreasing : Antitone (hodge T x) := fun _ _ t => BoundaryMixed.decreases T h t x
abbrev X := (Deligne.Conjugation.lattice (P.lattice.full x)).flags (hodge T x) (decreasing T D h x)

theorem comparison (i : Fin (l+1)) : (A).W i.val=weights T x i :=
  (MixedStrictness.steps_eq D.image (J).steps x i).trans (SchmidGeometric.weight_eq T D h x i)

theorem left (p : ℤ) : (A).F p=(X T D h x).flag false p := SchmidGeometric.flag_eq T D h x p
theorem right (p : ℤ) : (A).G p=(X T D h x).flag true p :=
  congrArg (Submodule.comap (MixedStrictness.starV P x)) (SchmidGeometric.flag_eq T D h x p)

theorem graded (i : Fin l) : Opposed (X T D h x) (original T x) (k i.val) := by
  have t := SaitoDegree.chain T D h x
  have u : original T x (k i.val)=(A).W (i.val+1) := (t.exact_step _).trans (comparison T D h x i.succ).symm
  have v : original T x (k i.val-1)=(A).W i.val := (t.previous _).trans (comparison T D h x i.castSucc).symm
  have b (p : ℤ) : k i.val+1-(k i.val+1-p)=p := by omega
  constructor
  · intro s p
    cases s
    · simp only [Bool.not_false,←left,←right,u,v]
      exact (A).spans _ i.isLt p
    simp only [Bool.not_true,←left,←right,u,v]
    rw [sup_comm (_ ⊓ _) (_ ⊓ _)]
    simpa only [b] using (A).spans _ i.isLt (k i.val+1-p)
  intro s p
  cases s
  · simp only [Bool.not_false,←left,←right,u,v]
    exact (A).disjoint _ i.isLt p
  simp only [Bool.not_true,←left,←right,u,v]
  intro a ha c hc d
  have r := (A).disjoint _ i.isLt (k i.val+1-p) c hc a (by rwa [b]) (by rwa [add_comm])
  simpa only [add_sub_cancel_right] using ((A).W i.val).sub_mem d r

theorem opposition (m : ℤ) : Opposed (X T D h x) (original T x) m := by
  by_cases j : ∃i:Fin l,k i.val=m
  · obtain ⟨i,rfl⟩ := j;exact graded T D h x i
  have t : original T x m=original T x (m-1) := KashiwaraWeights.empty _ _ m (not_exists.mp j)
  exact ⟨fun _ _ => t.le.trans le_sup_right,fun _ _ _ a _ _ _ => t.le a.2⟩


end SharpPeriods.SaitoSplit
