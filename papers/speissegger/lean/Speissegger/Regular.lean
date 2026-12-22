module

public import Speissegger.Regular.Source
public import Speissegger.Regular.Quadratic
public import DulacOmin.Theorems

/-!
# O-minimality of almost regular germs

A holomorphic continuation in the negative-logarithm coordinate together
with polynomial-exponential asymptotics on a standard quadratic domain
suffices. The exponents need not have finite rational rank. The same
structure works for the larger class with sublinear power boundaries.
-/

@[expose] public section
noncomputable section
open Function Set Filter Topology
open Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Regular

theorem definable_ray {s : Series} {D : ℝ} {k : ℕ} {G : ℂ → ℂ} {g : ℝ → ℝ}
    (h : s.Represents D k G) (hr : ∀ᶠ t : ℝ in atTop, G t = (g t : ℂ)) :
    ∃ b : ℝ, 0 ≤ b ∧ DefMap sourceAtoms (Ioi b) g := by
  obtain ⟨b,hb,ha,hc⟩ := code_ray h hr
  exact ⟨b, hb, (Chart.ray b).graph (ha.mono Ioi_subset_Ici_self) hc⟩

theorem HasExpansion.definable {f : ℝ → ℝ} (h : HasExpansion f) :
    ∃ δ > 0, DefMap sourceAtoms (Ioo 0 δ) f := by
  obtain ⟨D,k,s,G,h,hr⟩ := h
  let g := fun t : ℝ => f (Real.exp (-t))
  obtain ⟨b,_,ha,hc⟩ := code_ray (f := g) h hr
  let δ := Real.exp (-b)
  let U := Ioo 0 δ
  let m := fun x => -Real.log x
  have hd : 0 < δ := Real.exp_pos _
  have hm : MapsTo m U (Ioi b) := by
    intro x hx
    have he := Real.log_lt_log hx.1 hx.2
    change Real.log x < Real.log (Real.exp (-b)) at he
    rw [Real.log_exp] at he
    change b < -Real.log x
    linarith
  have hma : AnalyticOnNhd ℝ m U := fun x hx => (analyticAt_log hx.1).neg
  have hmc : Code sourceAtoms U m := (Code.var.log (fun _ hx => hx.1)).neg
  have hga : AnalyticOnNhd ℝ (g ∘ m) U :=
    fun x hx => (ha _ (hm hx).le).comp (hma _ hx)
  have hg : DefMap sourceAtoms U (g ∘ m) := (Chart.interval hd).graph hga (hc.comp hmc hm)
  exact ⟨δ, hd, hg.congr fun x hx => by simp [g,m,Real.exp_log hx.1]⟩

theorem QuadraticExpansion.definable {f : ℝ → ℝ} (h : QuadraticExpansion f) :
    ∃ δ > 0, DefMap sourceAtoms (Ioo 0 δ) f :=
  h.hasExpansion.definable

/-- A single o-minimal expansion of the real analytic exponential field
defines short representatives of all the quadratic germs. -/
theorem almost_regular :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧
      ∀ f : ℝ → ℝ, QuadraticExpansion f → ∃ δ > 0, DefMap sourceAtoms (Ioo 0 δ) f :=
  ⟨source_oMinimal, common_expansion.expands, fun _ h => h.definable⟩

/-- All the graph predicates in Mathlib's first-order semantics, including
the short representatives, use a single language with all restricted analytic
functions. The language with exponential and all source relations also works. -/
theorem quadratic_language : Named.Simultaneous sourceAtoms {f | QuadraticExpansion f} :=
  Named.simultaneous common_expansion (fun _ h => QuadraticExpansion.definable h)

/-- The larger expansion can simultaneously name all the previous elementary
passage germs and all series with the sublinear-power continuation. -/
theorem joint_language :
    Named.Simultaneous sourceAtoms (Named.elementaryGerms ∪ {f | HasExpansion f}) := by
  apply Named.simultaneous common_expansion
  rintro f (h | h)
  · exact Named.elementary_graphs common_expansion.individual f h
  exact HasExpansion.definable h

end Speissegger.Regular
