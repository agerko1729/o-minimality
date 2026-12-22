module

public import Speissegger.Regular.Action
public import Hilbert16.Interior.LinkRead
public import Hilbert16.Interior.LinkArg
public import Hilbert16.Insertion.ReadElementary
public import DulacOmin.Source

/-!
# Admission of a real ray to the common source algebra

A bounded selected argument is ordinary analytic. A diverging selected
argument is a positive clock. Independent displacements then give all
directional jets before the argument selection.
-/

@[expose] public section
noncomputable section
open Function Set Filter Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge Hilbert16.Flags
open Elimination DulacOmin
namespace Speissegger.Regular

variable {s : Series} {D b : ℝ} {k : ℕ} {G : ℂ → ℂ} {f : ℝ → ℝ}

lemma real_region {t : ℝ} (ht : 0 < t) (hD : D < t) : (t : ℂ) ∈ region D k := by
  refine ⟨hD, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_re, pow_succ']
  exact mul_lt_mul_of_pos_right hD (pow_pos ht _)

lemma analytic_ray (h : s.Represents D k G) (hr : ∀ᶠ t : ℝ in atTop, G t = (f t : ℂ)) :
    ∀ᶠ t : ℝ in atTop, AnalyticAt ℝ f t := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop D, eventually_gt_atTop M] with t ht hd hm
  have ha : AnalyticAt ℝ G (t : ℂ) := (h.analytic _ (real_region ht hd)).restrictScalars
  have hh : AnalyticAt ℝ (fun u : ℝ => (G u).re) t :=
    (Complex.reCLM.analyticAt _).comp (ha.comp_of_eq (Complex.ofRealCLM.analyticAt t) rfl)
  refine hh.congr ?_
  filter_upwards [Ioi_mem_nhds hm] with u hu
  simp only [hM u hu.le, Complex.ofReal_re]

abbrev rayAtom (hf : AnalyticOnNhd ℝ f (Ici b)) : Atom where
  A := space ℝ
  B := space ℝ
  box := Ioi b
  openBox := isOpen_Ioi
  f := f
  extension := by simpa only [closure_Ioi] using hf

lemma displaced {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {q : (Fin n → ℝ) →L[ℝ] ℝ} (H : Bridge.Clock C (q ∘ C.back))
    (h : s.Represents D k G) (hr : ∀ᶠ t : ℝ in atTop, G t = (f t : ℂ)) :
    Links.Displaced C q f := by
  let v := ContinuousLinearMap.id ℝ ℝ
  refine ⟨G ∘ Links.action H v, 0, action H v h, ?_⟩
  have ht := Links.high C q v H
  have hw : ∀ᶠ w in Links.near C ℝ, AnalyticAt ℝ f (Links.arg C q w) ∧
      (G ∘ Links.action H v) (Links.eval C w.1 w.2) = (f (Links.arg C q w) : ℂ) := by
    filter_upwards [ht.eventually (analytic_ray h hr), ht.eventually hr] with w ha hr
    refine ⟨ha, ?_⟩
    rw [comp_apply, Links.action_eq]
    exact hr
  exact Layout.nested_eventual hw

lemma source_atom (h : s.Represents D k G) (hr : ∀ᶠ t : ℝ in atTop, G t = (f t : ℂ))
    (hb : 0 ≤ b) (hf : AnalyticOnNhd ℝ f (Ici b)) : rayAtom hf ∈ sourceAtoms := by
  intro n z C q hi l
  have h₀ : ∀ᶠ i in atTop, 0 ≤ q (z (C.σ i)) := hi.mono fun _ hi => hb.trans hi.le
  rcases linear_clock C q h₀ with ⟨A,c,hA⟩ | H
  · have ht : Tendsto (fun i => q (z (C.σ i))) atTop (𝓝 (A C.box.b + c)) := by
      refine (((A.continuous.tendsto _).comp C.box.hy).add_const c).congr' ?_
      filter_upwards [C.domain] with i hx
      exact (hA (C.box.atHit i)).symm.trans (congrArg q (C.back_coords hx))
    exact Atom.bounded_channels q hi (ht.norm.eventually_le_const (lt_add_one _)) l
  exact (displaced H.some h hr).read l

theorem code_ray (h : s.Represents D k G) (hr : ∀ᶠ t : ℝ in atTop, G t = (f t : ℂ)) :
    ∃ b : ℝ, 0 ≤ b ∧ AnalyticOnNhd ℝ f (Ici b) ∧ Code sourceAtoms (Ioi b) f := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (analytic_ray h hr)
  let t := max b 0
  have ht : 0 ≤ t := le_max_right _ _
  have hf : AnalyticOnNhd ℝ f (Ici t) := fun x hx => hb x ((le_max_left b 0).trans hx)
  exact ⟨t, ht, hf, Code.atom (T := sourceAtoms) (a := rayAtom hf) (.transfer (source_atom h hr ht hf))⟩

end Speissegger.Regular
