module

public import PeriodHodgeCoordinates.Determinants
public import PeriodHodgeCoordinates.Plane

@[expose] public section

/-!
# Meromorphic ratios descend through an étale table
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}

/-- Division by zero is zero. The denominator may vanish identically
on a sheet or a line. No density assumption is made. -/
def Ratio (t : Fin n → R) (f : Pt R → ℂ) : Prop :=
  ∀ x,∃ (u : RationalSections.Local t x) (a b : V n → ℂ),
    AnalyticAt ℂ a (coords t x) ∧ AnalyticAt ℂ b (coords t x) ∧
      f ∘ u.g =ᶠ[𝓝 (coords t x)] a / b

theorem coeff (T : Table t) (h : Ratio t f) (i : Fin T.m) :
    OnCurves T.H (fun y => T.coeff f y i) := by
  intro a b w hw
  let l := RationalFunctions.line a b
  let z := l w
  let p := fun j => (T.enum hw j).val
  have ep (j) : coords t (p j) = z := (T.enum hw j).property
  choose u v q hv hq he using fun j => h (p j)
  simp only [ep] at hv hq he
  let M := fun y => T.mat (fun j => (u j).g y)
  have hm : M z = T.mat p := by
    unfold M
    congr 1
    funext j
    simpa only [ep] using (u j).center
  have hd : (M z).det ≠ 0 := by rw [hm]; exact T.det hw
  have ha (j k) : AnalyticAt ℂ (fun y => M y j k) z := by
    have hh := (u j).analytic (T.b k)
    rw [ep] at hh
    exact hh
  let g := fun y j => f ((u j).g y)
  have hg : ∀ᶠ y in 𝓝 z,(M y).det ≠ 0 ∧ (M y).mulVec (T.coeff f y) = g y := by
    have eg : ∀ᶠ y in 𝓝 z,∀ j, coords t ((u j).g y) = y :=
      eventually_all.mpr fun j => by simpa only [ep] using (u j).right
    filter_upwards [eg,(op T.H).eventually_mem hw,
      (RationalSections.analytic_det ha).continuousAt.eventually_ne hd] with y ey hy hn
    refine ⟨hn,funext fun j => ?_⟩
    change (∑ k,(u j).g y (T.b k) * T.coeff f y k) = f ((u j).g y)
    rw [← T.represents f hy _ (ey j)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hl : AnalyticAt ℂ l w := line_analytic ..
  refine solve (z := w) (M := M ∘ l) (u := T.coeff f ∘ l) (f := g ∘ l)
    (fun j k => ((ha j k).comp (f := l) hl).meromorphicAt) ?_ (hl.continuousAt.eventually hg) i
  intro j
  refine (((hv j).comp (f := l) hl).meromorphicAt.div ((hq j).comp (f := l) hl).meromorphicAt).congr ?_
  exact (hl.continuousAt.eventually (he j).symm).filter_mono nhdsWithin_le_nhds

end SharpPeriods.HodgeCoordinates
