module

public import PeriodKashiwaraRank.Theorem
public import PeriodAdmissibleTate

@[expose] public section

/-!
# Monodromy weights of an arbitrary mixed Hodge–Tate degeneration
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



abbrev data := (⟨MixedFlags.betti T.W T.G T.a,T.graded⟩ : MixedComparison.Data P T.n)
def Tate := AdmissibleTate.Diagonal (data T) ∧ ∀ i : Fin l,k i.val%2=0

theorem diagonal (t : ∀ i,T.n i=0) : Tate T := by
  refine ⟨AdmissibleTate.diagonal t,fun i => ?_⟩
  have b := T.index i
  rw [t] at b
  omega

include T in
theorem indices : StrictMono (centers (l:=l) k) := by
  cases l with
  | zero => exact fun i => i.elim0
  | succ l =>
    apply Fin.strictMono_iff_lt_succ.mpr
    exact fun i => T.increasing i.val (by have := i.isLt;omega)

variable (t : Tate T)
include h t
theorem monodromy {s : Schemes.Point S} {γ : Path s s} (v : RelativeBetti.Monodromy.Conclusion P γ) :
    AdmissibleBetti.C2 γ (weights T) (centers k) ∧
    AdmissibleBetti.MQ γ (weights T) (centers k)=AdmissibleGraded.level (AdmissibleBetti.rational (weights T) s) (centers k) ∧
    AdmissibleBetti.MC γ (weights T) (centers k)=AdmissibleGraded.level (weights T s) (centers k) := by
  have w : RationalHodge.Weights (data T) := ⟨fun x i => h.rising i x,h.parallel⟩
  exact AdmissibleTate.tate w T.rational t.1 (indices T) t.2 v


end SharpPeriods.KashiwaraTate
