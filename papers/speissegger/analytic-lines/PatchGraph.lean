module
public import PatchData
public import Mathlib.Analysis.Analytic.Constructions

/-!
# A restricted analytic formula for a signed sum

Use the same linear coordinates for every term in the graph formula.
The square of the positive part of the gap is the square function
restricted to [0,r²], since the gap never exceeds r². Each coordinate
of the local generator is restricted to its own analytic box. Outside
that box the weight vanishes, so the product always gives the desired
weighted coordinate. No assumption on the generator there is needed.
-/

@[expose] public section
noncomputable section
open Set FirstOrder.Language
namespace Speissegger.AnalyticLines
open Question FamilyQuestion Cyclicity
set_option autoImplicit false

namespace GraphTerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev coords := (Module.finBasis ℝ E).equivFunL
private abbrev Tm (n : ℕ) := restrictedField.Term (Fin n)

private def Rep (f : E → ℝ) :=
  ∃ t : Tm (Module.finrank ℝ E), ∀ x, t.realize (coords x) = f x

private theorem const (a : ℝ) : Rep (fun _ : E => a) :=
  ⟨.func (.constant a) Fin.elim0, fun _ => rfl⟩

private theorem Rep.add {f g : E → ℝ} (hf : Rep f) (hg : Rep g) :
    Rep (fun x => f x + g x) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  refine ⟨.func .add ![t, u], fun x => ?_⟩
  exact congrArg₂ (· + ·) (ht x) (hu x)

private theorem Rep.mul {f g : E → ℝ} (hf : Rep f) (hg : Rep g) :
    Rep (fun x => f x * g x) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  refine ⟨.func .multiply ![t, u], fun x => ?_⟩
  exact congrArg₂ (· * ·) (ht x) (hu x)

private theorem Rep.sub {f g : E → ℝ} (hf : Rep f) (hg : Rep g) :
    Rep (fun x => f x - g x) := by
  obtain ⟨t, ht⟩ := hg
  have hn : Rep (fun x => -g x) :=
    ⟨.func .negate (fun _ => t), fun x => congrArg Neg.neg (ht x)⟩
  simpa only [sub_eq_add_neg] using hf.add hn

private theorem sum {ι : Type} [Fintype ι] {f : ι → E → ℝ}
    (h : ∀ i, Rep (f i)) : Rep (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset ι, Rep (fun x => ∑ i ∈ s, f i x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) 0
  | insert i s hi hs =>
    simpa only [Finset.sum_insert hi] using (h i).add hs

private theorem linear (L : E →L[ℝ] ℝ) : Rep L := by
  let b := Module.finBasis ℝ E
  have hv (i : Fin (Module.finrank ℝ E)) : Rep (fun x => b.equivFun x i) :=
    ⟨.var i, fun _ => rfl⟩
  have he : (fun x => ∑ i, b.equivFun x i * L (b i)) = (L : E → ℝ) := by
    funext x
    simp only [← smul_eq_mul, ← map_smul, ← map_sum, b.sum_equivFun]
  rw [← he]
  exact sum fun i => (hv i).mul (const (L (b i)))

private theorem restrict {n : ℕ} {f : E → Fin n → ℝ} {a b : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} (hf : ∀ i, Rep (fun x => f x i))
    (hu : AnalyticOnNhd ℝ u (Icc a b)) : Rep (fun x => (Icc a b).indicator u (f x)) := by
  choose t ht using hf
  refine ⟨.func (.restricted a b u hu) t, fun x => ?_⟩
  exact congrArg ((Icc a b).indicator u) (funext fun i => ht i x)

private theorem eq_term {n : ℕ} (u v : Tm n) :
    (univ : Set ℝ).Definable restrictedField {z | u.realize z = v.realize z} := by
  apply Set.Definable.mono (B := univ) _ (empty_subset _)
  exact empty_definable_iff.mpr ⟨u.equal v, Set.ext fun z => Formula.realize_equal.symm⟩

private theorem dot_self {f : E → Space}
    (h : ∀ L : Space →L[ℝ] ℝ, Rep (fun x => L (f x))) :
    Rep (fun x => dot (f x) (f x)) := by
  let p := ContinuousLinearMap.fst ℝ Plane ℝ
  have h₁ := h ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp p)
  have h₂ := h ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp p)
  have h₃ := h (ContinuousLinearMap.snd ℝ Plane ℝ)
  exact ((h₁.mul h₁).add (h₂.mul h₂)).add (h₃.mul h₃)

variable {k m : ℕ}
private abbrev W (k : ℕ) := Point k × Space
private abbrev inp (k : ℕ) := ContinuousLinearMap.fst ℝ (Point k) Space
private abbrev phase (k : ℕ) := (ContinuousLinearMap.snd ℝ (Param k) Space).comp (inp k)

private theorem gap_rep (P : Patch k) :
    Rep (fun x : W k => gap P.center P.radius x.1) := by
  let a := (ContinuousLinearMap.fst ℝ (Param k) Space).comp (inp k)
  have h (i : Fin k) : Rep (fun x : W k => (x.1.1 i - P.center.1 i)^2) := by
    have h₁ : Rep (fun x : W k => x.1.1 i - P.center.1 i) :=
      (linear ((ContinuousLinearMap.proj i).comp a)).sub (const (P.center.1 i))
    simpa only [pow_two] using h₁.mul h₁
  have hv (L : Space →L[ℝ] ℝ) : Rep (fun x : W k => L (x.1.2 - P.center.2)) := by
    simp only [map_sub]
    exact (linear (L.comp (phase k))).sub (const (L P.center.2))
  exact ((const (P.radius ^ 2)).sub (sum h)).sub (dot_self hv)

private theorem gap_le (P : Patch k) (x : Point k) : gap P.center P.radius x ≤ P.radius^2 := by
  have h₁ : 0 ≤ ∑ i, (x.1 i - P.center.1 i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ (v : Space) : 0 ≤ dot v v :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  exact (sub_le_self _ (h₂ (x.2 - P.center.2))).trans (sub_le_self _ h₁)

private theorem weight_rep (P : Patch k) : Rep (fun x : W k => P.weight x.1) := by
  let g := fun x : W k => gap P.center P.radius x.1
  let z := fun x : W k => fun _ : Fin 1 => g x
  let B := Icc (0 : Fin 1 → ℝ) (fun _ => P.radius^2)
  let u := fun t : Fin 1 → ℝ => t 0 ^ 2
  have hu : AnalyticOnNhd ℝ u B :=
    fun t _ => ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).analyticAt t).pow 2
  have hz : Rep (fun x => B.indicator u (z x)) :=
    restrict (fun _ => gap_rep P) hu
  suffices (fun x => B.indicator u (z x)) = (fun x : W k => P.weight x.1) by
    rwa [this] at hz
  funext x
  change B.indicator u (z x) = (max 0 (g x))^2
  by_cases h : 0 ≤ g x
  · have hx : z x ∈ B := ⟨fun _ => h, fun _ => gap_le P x.1⟩
    rw [indicator_of_mem hx, max_eq_right h]
  have hx : z x ∉ B := fun hB => h (hB.1 0)
  rw [indicator_of_notMem hx, max_eq_left (le_of_not_ge h), zero_pow (by decide : 2 ≠ 0)]

private theorem weighted_rep (P : Patch k) (L : Space →L[ℝ] ℝ) :
    Rep (fun x : W k => P.weight x.1 * L (P.V x.1)) := by
  let e := coordinates k
  let B := Icc P.lo P.hi
  let u := fun z => L (P.V (e.symm z))
  have hu : AnalyticOnNhd ℝ u B := by
    intro z hz
    have h : e.symm z ∈ e ⁻¹' B := by simpa using hz
    exact (L.analyticAt _).comp ((P.analytic _ h).comp (e.symm.toContinuousLinearMap.analyticAt z))
  have hz : Rep (fun x : W k => B.indicator u (e x.1)) :=
    restrict (fun i => linear ((ContinuousLinearMap.proj i).comp
      (e.toContinuousLinearMap.comp (inp k)))) hu
  have hp := (weight_rep P).mul hz
  suffices (fun x : W k => P.weight x.1 * B.indicator u (e x.1)) =
      (fun x : W k => P.weight x.1 * L (P.V x.1)) by rwa [this] at hp
  funext x
  by_cases h : 0 ≤ gap P.center P.radius x.1
  · have hx : e x.1 ∈ B := P.inside x.1 h
    simp only [indicator_of_mem hx, u, e.symm_apply_apply]
  have hw : P.weight x.1 = 0 := by simp [Patch.weight, max_eq_left (le_of_not_ge h)]
  rw [hw, zero_mul, zero_mul]

private theorem signed_rep (P : Fin m → Patch k) (s : Fin m → Bool) (L : Space →L[ℝ] ℝ) :
    Rep (fun x : W k => L (signed (generators P) s x.1)) := by
  simp only [signed, generators, map_sum, map_smul, smul_eq_mul]
  exact sum fun i => (const (sign s i)).mul (weighted_rep (P i) L)

end GraphTerm

open GraphTerm

/-- The sphere equation and equality of all output coordinates use
one system of variables for the input-output pair. -/
theorem patches_graph {k m : ℕ} (P : Fin m → Patch k) (s : Fin m → Bool) :
    Given restrictedField (graph (univ ×ˢ sphere) (signed (generators P) s)) := by
  let n := Module.finrank ℝ (W k)
  let e := coords (E := W k)
  have hd : Rep (fun x : W k => dot x.1.2 x.1.2) :=
    dot_self fun L => linear (L.comp (phase k))
  obtain ⟨d, hd⟩ := hd
  obtain ⟨one, ho⟩ := const (E := W k) 1
  let v := coords (E := Space)
  let L := fun i => (ContinuousLinearMap.proj i).comp v.toContinuousLinearMap
  choose t ht using fun i => signed_rep P s (L i)
  choose u hu using fun i => linear ((L i).comp (ContinuousLinearMap.snd ℝ (Point k) Space))
  let S : Set (Fin n → ℝ) := {z | ∀ i, (t i).realize z = (u i).realize z}
  have hS : (univ : Set ℝ).Definable restrictedField S := by
    unfold S
    rw [ofPred_forall]
    exact definable_iInter_of_finite fun i => eq_term (t i) (u i)
  refine ⟨n, {z | d.realize z = one.realize z} ∩ S, e.toContinuousLinearMap,
    (eq_term d one).inter hS, ?_⟩
  ext x
  change ((x.1.1 ∈ univ ∧ dot x.1.2 x.1.2 = 1) ∧ signed (generators P) s x.1 = x.2) ↔
    (d.realize (coords x) = one.realize (coords x) ∧
      ∀ i, (t i).realize (coords x) = (u i).realize (coords x))
  simp only [mem_univ, true_and, hd, ho, ht, hu]
  refine and_congr_right fun _ => ?_
  change signed (generators P) s x.1 = x.2 ↔ ∀ i, v (signed (generators P) s x.1) i = v x.2 i
  exact ⟨fun h i => by rw [h], fun h => v.injective (funext h)⟩

end Speissegger.AnalyticLines
