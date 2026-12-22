module

public import Speissegger.Boundary.Oscillation
public import Mathlib.Tactic.FinCases

/-! # No o-minimal ordered real field defines these first hits -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Boundary
open Question

set_option autoImplicit false

lemma cuts (a : ℝ) : ∀ᶠ x in 𝓝[>] (0:ℝ), x ≠ a ∧ (x < a ↔ 0 < a) ∧ (a < x ↔ a ≤ 0) := by
  rcases lt_or_ge 0 a with ha | ha
  · filter_upwards [Ioo_mem_nhdsGT ha] with x hx
    exact ⟨hx.2.ne,iff_of_true hx.2 ha,iff_of_false hx.2.not_gt ha.not_ge⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hh := ha.trans_lt hx
  exact ⟨hh.ne',iff_of_false hh.not_gt ha.not_gt,iff_of_true hh ha⟩

lemma steady {S : Set ℝ} (h : PointOrInterval S) :
    ∃ q : Prop, ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ S ↔ q := by
  rcases h with ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | rfl
  · exact ⟨False,(cuts a).mono fun x hx => iff_false_intro hx.1⟩
  · exact ⟨a ≤ 0 ∧ 0 < b, ((cuts a).and (cuts b)).mono fun x hx =>
      and_congr hx.1.2.2 hx.2.2.1⟩
  · exact ⟨0 < a, (cuts a).mono fun _ hx => hx.2.1⟩
  · exact ⟨a ≤ 0, (cuts a).mono fun _ hx => hx.2.2⟩
  exact ⟨True,Eventually.of_forall fun _ => Iff.rfl⟩

lemma stable {L : FirstOrder.Language} [L.Structure ℝ] (h : OMinimal L)
    {A S : Set ℝ} (hs : A.Definable₁ L S) :
    ∃ v > (0:ℝ), ∀ x ∈ Ioo 0 v, ∀ y ∈ Ioo 0 v, x ∈ S ↔ y ∈ S := by
  obtain ⟨n,P,rfl,hP⟩ := h A S hs
  choose q hq using fun i => steady (hP i)
  obtain ⟨v,hv,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_all.mpr hq)
  refine ⟨v,hv,fun x hx y hy => ?_⟩
  simp only [mem_iUnion]
  exact exists_congr (fun i => (hg hx i).trans (hg hy i).symm)

theorem obstruction : Obstruction := by
  intro L _ ho hsq δ hδ r hr hh
  have hd : (univ : Set ℝ).DefinableMap L (fun x : Fin 1 → ℝ => ![x 0,(x 0)^2]) := by
    intro i
    fin_cases i
    · exact DefinableFun.proj L
    exact hsq
  have hs : (univ : Set ℝ).Definable₁ L {x | (x,x^2) ∈ hits δ r} :=
    Definable.preimage_map hd hh
  obtain ⟨v,hv,hg⟩ := stable ho hs
  obtain ⟨x,hx,y,hy,hyes,hno⟩ := switches hv hδ hr
  exact hno ((hg x hx y hy).mp hyes)

theorem obstruction_real_field (U : Set (ℝ → ℝ)) (P : Predicates)
    (ho : OMinimal (language U P)) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ¬ (univ : Set ℝ).Definable₂ (language U P) (hits δ r) := by
  let t : (language U P).Term (Fin 1) := .func .multiply (fun _ => .var 0)
  have he : t.realize = (fun x : Fin 1 → ℝ => (x 0)^2) := funext fun x => (pow_two (x 0)).symm
  have hf : (univ : Set ℝ).DefinableFun (language U P) (fun x : Fin 1 → ℝ => (x 0)^2) := by
    rw [← he]
    exact t.definableFun_realize.mono (empty_subset _)
  exact obstruction _ ho hf _ hδ _ hr

end Speissegger.Boundary
