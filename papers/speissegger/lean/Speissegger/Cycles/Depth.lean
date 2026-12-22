module

public import Speissegger.Frechet.Cuts

@[expose] public section

/-! # Subdividing the physical first return to any connected section -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} {V : A × Plane → Plane} {B : Set A} {O : Set Plane}
  {H W : Set (A × Plane)}

def FirstDepth (V : A × Plane → Plane) (B : Set A) (O : Set Plane) (W : Set (A × Plane)) (n : ℕ) :=
  ∀ a ∈ B, IsPreconnected (sliceAt W a) → sliceAt W a ⊆ O → ∀ H ⊆ O,
    Disjoint H (sliceAt W a) → ∀ η T, Segment (field V a) H η 0 T →
      η 0 ∈ sliceAt W a → η T ∈ sliceAt W a → Split (field V a) η n 0 T

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

structure Access (V : A × Plane → Plane) (B : Set A) (O : Set Plane) : Prop where
  rules : Rules V B O
  bounds : ∀ W, Definable sourceAtoms W → ∃ n, FirstDepth V B O W n

theorem polynomial_access {d : ℕ} (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V) :
    Access V univ univ := by
  refine ⟨polynomial_rules hp hv,fun W hW => ?_⟩
  have hb : PlanarBound sourceAtoms := by
    intro X _ _ _ U hU
    exact family_bound source_tests hU
  obtain ⟨n,hn⟩ := Recovery.global_subsegment_depth hb hp.analytic hv hW
  refine ⟨n,fun a _ hc _ H hs hd η T h h₀ h₁ => ?_⟩
  exact split_chain (hp.analytic a) hs h (fun _ _ => mem_univ _) (Set.disjoint_right.mp hd h₁)
    (hn a H H η 0 T 0 T hc hd h h₀ h₁ le_rfl le_rfl hd h)

theorem analytic_access (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    Access V B (Metric.ball 0 1) := by
  have hr := analytic_rules hB hb ha
  refine ⟨hr,fun W hW => ?_⟩
  obtain ⟨n,hn⟩ := Recovery.analytic_depth hB hb ha hW
  refine ⟨n,fun a ha hc hs H hsub hd η T h h₀ h₁ => ?_⟩
  have hm := Recovery.segment_maps h (hs h₀) (hs h₁) hsub
  exact split_chain (hr.analytic a ha) hsub h hm (Set.disjoint_right.mp hd h₁)
    (hn a ha H η T hc hs hm hd h h₀ h₁ 0 T le_rfl h.lt le_rfl)

def matched (M : Gauge) (V : A × Plane → Plane) (γ : A → ℝ → Plane)
    (B : Set A) (O : Set Plane) (H : Set (A × Plane)) (n : ℕ) : Set ((A × Ends) × ℝ) :=
  {w | w.1 ∈ Frechet.domain B O ∧ Matching M (γ w.1.1) (field V w.1.1)
      (sliceAt H w.1.1) w.2 n w.1.2.1 w.1.2.2 0 1}

theorem named_matched (M : Gauge) {γ : A → ℝ → Plane} (h : Rules V B O) (hg : Reference B γ)
    (hh : Definable sourceAtoms H) (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (n : ℕ) :
    Definable sourceAtoms (matched M V γ B O H n) := by
  let z := DefMap.var (T := sourceAtoms) (X := (A × Ends) × ℝ)
  have hk := h.named_matching (M := M) hg hh hs n
  convert (z.fst.pair ((DefMap.const ((0,1):Pair)).pair z.snd)).test hk.named using 1
  refine Set.ext fun _ => ?_
  exact ⟨fun h => ⟨⟨h.1,⟨le_rfl,zero_le_one⟩,zero_le_one,le_rfl⟩,h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

end Speissegger.Cycles
