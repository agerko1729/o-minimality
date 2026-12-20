module

public import PeriodMixedStrictness.Image
public import PeriodMixedStrictness.Graded

@[expose] public section

/-!
# The rational mixed Hodge filtrations on Betti fibers satisfy opposition
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

open Hodge.Decomposition MixedComparison
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
  (t : Graded D.identify B) (x : Schemes.Point S) (i : Fin l)

open RationalHodge
variable (r : RationalData (data t))

def steps (n : ℕ) := W D B x ⟨min n l,by omega⟩

theorem steps_eq (j : Fin (l+1)) : steps D B x j.val = W D B x j := by
  unfold steps
  congr 1
  exact Fin.ext (min_eq_left (by omega))

def Indexed (k : ℕ → ℤ) := (∀ n, n+1 < l → k n < k (n+1)) ∧ ∀ i, weightOf D B i = k i.val

def realization {k : ℕ → ℤ} (q : Indexed D B k) : Opposed (MixedComparison.V P x) l k where
  W := steps D B x
  F := F D B x
  G := barF D B x
  first := (steps_eq D B x 0).trans (t.first x)
  last := (steps_eq D B x (Fin.last l)).trans (t.last x)
  inc n hn := by
    let i : Fin l := ⟨n,hn⟩
    exact (steps_eq D B x i.castSucc).le.trans ((Part.le_space D.identify _ _ (B.increases i) x).trans
      (steps_eq D B x i.succ).ge)
  order := q.1
  down := down_fiber D B x
  other := fun _ _ h => Submodule.comap_mono (down_fiber D B x h)
  top := exhaustive D B t x
  bot := separated D B t x
  spans n hn p := by
    let i : Fin l := ⟨n,hn⟩
    have a : steps D B x n = W D B x i.castSucc := steps_eq D B x i.castSucc
    have b : steps D B x (n+1) = W D B x i.succ := steps_eq D B x i.succ
    rw [a,b,show k n = weightOf D B i from (q.2 i).symm]
    exact spans D B t x i r p
  disjoint n hn p := by
    let i : Fin l := ⟨n,hn⟩
    have a : steps D B x n = W D B x i.castSucc := steps_eq D B x i.castSucc
    have b : steps D B x (n+1) = W D B x i.succ := steps_eq D B x i.succ
    rw [a,b,show k n = weightOf D B i from (q.2 i).symm]
    exact disjoint D B t x i r p

end SharpPeriods.MixedStrictness
