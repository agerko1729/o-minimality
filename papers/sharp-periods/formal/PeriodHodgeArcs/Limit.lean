module

public import PeriodHodgeArcs.Algebraic

@[expose] public section

/-!
# Convergence of meromorphic arcs in projective coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)
open HodgeCoordinates
variable {ι : Type} (p : Pt R → ι → ℂ)
variable [Fintype ι] {r : ℕ} (b : Fin r → R)

def inChart (j : Fin r) (x : Pt R) : V r := fun i => x (b i) / x (b j)

def locus (j : Fin r) := inChart b j '' {x | x (b j) ≠ 0}

theorem limit (h : ∀ x : Pt R,∃ j,x (b j) ≠ 0) (x : ℂ → Pt R) (hx : Arc x) :
    ∃ (j : Fin r) (u : ℂ → V r),AnalyticAt ℂ u 0 ∧ u 0 ∈ closure (locus b j) ∧
      ∀ᶠ z in 𝓝[≠] 0,x z (b j) ≠ 0 ∧ u z = inChart b j (x z) := by
  let v := fun z i => x z (b i)
  have hn (z) : v z ≠ 0 := by
    obtain ⟨i,hi⟩ := h (x z)
    exact fun e => hi (congrFun e i)
  obtain ⟨g,hg,hu,he⟩ := remove v (meromorphic_vector v (fun i => hx (b i))) (Eventually.of_forall hn)
  obtain ⟨j,hj⟩ : ∃ j,g 0 j ≠ 0 := by
    by_contra! ht
    exact hu (funext ht)
  let u := fun z i => g z i / g z j
  have ha := analyticAt_pi_iff.mp hg
  have hv : AnalyticAt ℂ u 0 := AnalyticAt.pi fun i => (ha i).div (ha j) hj
  have hl : ∀ᶠ z in 𝓝[≠] 0,x z (b j) ≠ 0 ∧ u z = inChart b j (x z) := by
    filter_upwards [he,((ha j).continuousAt.eventually_ne hj).filter_mono nhdsWithin_le_nhds] with z e hz
    obtain ⟨c,hc,ev⟩ := e
    have eq (i) : x z (b i) = c * g z i := congrFun ev i
    exact ⟨by rw [eq]; exact mul_ne_zero hc hz,funext fun i => by
      rw [inChart,eq,eq,mul_div_mul_left _ _ hc]⟩
  exact ⟨j,u,hv,mem_closure_of_tendsto (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hl.mono fun z hz => ⟨x z,hz.1,hz.2.symm⟩),hl⟩

end SharpPeriods.HodgeArcs
