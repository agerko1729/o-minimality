module
public import BoundQuestion
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Linarith

/-!
# Restricted analytic graphs near compact sets

Use one linear coordinate system for the whole graph. Near a graph
point, test each output coordinate minus the prescribed value using
a restricted analytic symbol. A finite union of these pieces suffices.
Projection gives an open domain because the function is continuous
at each input encountered in the pieces.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology FirstOrder.Language
namespace Speissegger.CompactFamily
open Question FamilyQuestion
set_option autoImplicit false

variable {n : ℕ}

private abbrev Tm (n : ℕ) := restrictedField.Term (Fin n)
private abbrev Def {n : ℕ} (S : Set (Fin n → ℝ)) :=
  (univ : Set ℝ).Definable restrictedField S

private theorem lt_term (u v : Tm n) : Def {z | u.realize z < v.realize z} := by
  let R : restrictedField.Relations 2 := FamilyQuestion.Relation.less
  apply Set.Definable.mono (B := univ) _ (empty_subset _)
  apply empty_definable_iff.mpr
  refine ⟨R.formula₂ u v, Set.ext fun z => ?_⟩
  rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_rel₂]
  rfl

private theorem eq_term (u v : Tm n) : Def {z | u.realize z = v.realize z} := by
  apply Set.Definable.mono (B := univ) _ (empty_subset _)
  exact empty_definable_iff.mpr ⟨u.equal v, Set.ext fun z => Formula.realize_equal.symm⟩

private theorem def_forall {ι : Type} [Finite ι] {P : ι → (Fin n → ℝ) → Prop}
    (h : ∀ i, Def {z | P i z}) : Def {z | ∀ i, P i z} := by
  rw [ofPred_forall]
  exact definable_iInter_of_finite h

private def box (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ i, a i < z i ∧ z i < b i}

private theorem box_def (a b : Fin n → ℝ) : Def (box a b) := by
  let c := fun r : ℝ => (Term.func (.constant r) Fin.elim0 : Tm n)
  exact def_forall fun i => (lt_term (c (a i)) (.var i)).inter (lt_term (.var i) (c (b i)))

private theorem box_open (a b : Fin n → ℝ) : IsOpen (box a b) := by
  unfold box
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

private theorem box_sub (a b : Fin n → ℝ) : box a b ⊆ Icc a b :=
  fun _ h => ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩

private theorem small_box {z : Fin n → ℝ} {U : Set (Fin n → ℝ)} (h : U ∈ 𝓝 z) :
    ∃ a b, z ∈ box a b ∧ Icc a b ⊆ U := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨fun i => z i - r/2, fun i => z i + r/2, ?_, ?_⟩
  · intro i
    exact ⟨sub_lt_self _ (half_pos hr), lt_add_of_pos_right _ (half_pos hr)⟩
  intro w hw
  apply hs
  rw [mem_ball, dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq, abs_lt]
  have h₁ : z i - r/2 ≤ w i := hw.1 i
  have h₂ : w i ≤ z i + r/2 := hw.2 i
  constructor <;> linarith

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem def_zero {a b : Fin n → ℝ} {g : (Fin n → ℝ) → Y}
    (hg : AnalyticOnNhd ℝ g (Icc a b)) : Def {z ∈ box a b | g z = 0} := by
  let e := (Module.finBasis ℝ Y).equivFunL
  let f := fun i z => e (g z) i
  have hf (i) : AnalyticOnNhd ℝ (f i) (Icc a b) := by
    intro z hz
    let c := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    exact (c.analyticAt (g z)).comp (hg z hz)
  let t := fun i => (Term.func (.restricted a b (f i) (hf i)) Term.var : Tm n)
  let o : Tm n := .func (.constant 0) Fin.elim0
  have he : {z ∈ box a b | g z = 0} = box a b ∩ {z | ∀ i, (t i).realize z = o.realize z} := by
    ext z
    refine and_congr_right fun hz => ?_
    change g z = 0 ↔ ∀ i, (Icc a b).indicator (f i) z = 0
    simp only [indicator_of_mem (box_sub a b hz)]
    constructor
    · intro h i
      simp [f, h]
    intro h
    apply e.injective
    rw [map_zero]
    exact funext h
  rw [he]
  exact (box_def a b).inter (def_forall fun i => eq_term (t i) o)

/-- On an open neighborhood of a compact set an analytic map has a
graph given in the restricted analytic language of FamilyQuestion. -/
theorem given_near_compact {K : Set X} {f : X → Y}
    (hk : IsCompact K) (hf : AnalyticOnNhd ℝ f K) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ AnalyticOnNhd ℝ f D ∧ Given restrictedField (graph D f) := by
  let n := Module.finrank ℝ (X × Y)
  let e : (X × Y) ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ (X × Y)).equivFunL
  let φ := fun x => e (x, f x)
  let g := fun z => f (e.symm z).1 - (e.symm z).2
  have hφ (x) (h : AnalyticAt ℝ f x) : ContinuousAt φ x :=
    e.continuous.continuousAt.comp (continuousAt_id.prodMk h.continuousAt)
  have localGraph (x : K) :
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ φ x ∈ U ∧
        (∀ z ∈ U, AnalyticAt ℝ f (e.symm z).1) ∧ Def {z ∈ U | g z = 0} := by
    have he : (e.symm (φ x)).1 = (x : X) := by simp [φ]
    have hd : {z | AnalyticAt ℝ f (e.symm z).1} ∈ 𝓝 (φ x) :=
      (continuous_fst.comp e.symm.continuous).continuousAt
        (he.symm ▸ (hf x x.property).eventually_analyticAt)
    obtain ⟨a, b, hx, hs⟩ := small_box hd
    refine ⟨box a b, box_open a b, hx, (box_sub a b).trans hs, def_zero ?_⟩
    intro z hz
    have h := e.symm.toContinuousLinearMap.analyticAt z
    have hu : AnalyticAt ℝ (fun w => (e.symm w).1) z := analyticAt_fst.comp h
    have hv : AnalyticAt ℝ (fun w => (e.symm w).2) z := analyticAt_snd.comp h
    exact ((hs hz).comp_of_eq hu rfl).sub hv
  choose U ho hx ha hd using localGraph
  have hcomp : IsCompact (φ '' K) := hk.image_of_continuousOn
    (fun x h => (hφ x (hf x h)).continuousWithinAt)
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover U ho (by
    rintro _ ⟨x, h, rfl⟩
    exact mem_iUnion_of_mem (⟨x,h⟩ : K) (hx ⟨x,h⟩))
  let W := ⋃ i ∈ s, U i
  let D := φ ⁻¹' W
  have hW : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i
  have hD : AnalyticOnNhd ℝ f D := by
    intro x h
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
    simpa only [φ, e.symm_apply_apply] using ha i (φ x) hi
  refine ⟨D, isOpen_iff_mem_nhds.mpr (fun x h => hφ x (hD x h) (hW.mem_nhds h)),
    fun x h => hs ⟨x,h,rfl⟩, hD, n, ⋃ i ∈ s, {z ∈ U i | g z = 0},
    e.toContinuousLinearMap, definable_biUnion_finset hd s, ?_⟩
  ext ⟨x, y⟩
  change (φ x ∈ W ∧ f x = y) ↔ e (x,y) ∈ ⋃ i ∈ s, {z ∈ U i | g z = 0}
  simp only [mem_iUnion, mem_ofPred_eq, g, e.symm_apply_apply, sub_eq_zero]
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp h
    exact ⟨i, hi, hz, rfl⟩
  rintro ⟨i, hi, hz, rfl⟩
  exact ⟨mem_iUnion₂.mpr ⟨i, hi, hz⟩, rfl⟩

end Speissegger.CompactFamily
