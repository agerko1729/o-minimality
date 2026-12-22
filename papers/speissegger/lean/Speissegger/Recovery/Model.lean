module

public import Speissegger.Recovery.Radius
public import DulacOmin.Theorems

@[expose] public section

/-!
# Extending a compact analytic family in bounded phase coordinates

The auxiliary family is globally definable. Every phase fibre is
analytic on the plane. At parameters in the compact set the auxiliary
family agrees everywhere with a jointly analytic pullback.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior Hilbert16.Interior.Bridge
open DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {K : Set (A × Plane)}

structure Model (B : Set A) (V : A × Plane → Plane) where
  R : ℝ
  gt : 1 < R
  G : A × Plane → Plane
  known : DefMap sourceAtoms univ G
  analytic : ∀ a, AnalyticOnNhd ℝ (fun z => G (a,z)) univ
  eqn : ∀ a ∈ B, ∀ z, G (a,z) = transform R V (a,z)
  joint : AnalyticOnNhd ℝ (transform R V) (B ×ˢ univ)

theorem model_exists (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    Nonempty (Model B V) := by
  classical
  obtain ⟨R,hR,hV⟩ := outer_radius hB ha
  let C := B ×ˢ Metric.closedBall (0 : Plane) R
  let W := transform R V
  let G := transform R (C.indicator V)
  have hcdef : Definable sourceAtoms C := by
    let p := DefMap.var (T := sourceAtoms) (X := A × Plane)
    exact (p.fst.test hb).inter (p.snd.test (closedSquare_definable R))
  have hG : DefMap sourceAtoms univ G :=
    transform_definable hR (restricted_analytic (hB.prod (isCompact_closedBall _ _)) hcdef hV)
  have he (a : A) (hab : a ∈ B) (z : Plane) : G (a,z) = W (a,z) := by
    have hh : (a,direct R z) ∈ C := ⟨hab,Metric.ball_subset_closedBall (direct_bound hR z)⟩
    simp only [G,W,transform,indicator_of_mem hh]
  have hwa := transform_analytic hR hV
  have hw (a : A) (hab : a ∈ B) : AnalyticOnNhd ℝ (fun z => W (a,z)) univ :=
    fun z _ => (hwa (a,z) ⟨hab,mem_univ _⟩).comp (analyticAt_const.prod analyticAt_id)
  have hga (a : A) : AnalyticOnNhd ℝ (fun z => G (a,z)) univ := by
    by_cases hab : a ∈ B
    · rw [show (fun z => G (a,z)) = (fun z => W (a,z)) from funext (he a hab)]
      exact hw a hab
    have hzero : (fun z => G (a,z)) = fun _ => 0 := by
      funext z
      have hn : (a,direct R z) ∉ C := fun hh => hab hh.1
      simp [G,transform,indicator_of_notMem hn,divided]
    rw [hzero]
    exact fun _ _ => analyticAt_const
  exact ⟨⟨R,hR,G,hG,hga,he,hwa⟩⟩

end Speissegger.Recovery

