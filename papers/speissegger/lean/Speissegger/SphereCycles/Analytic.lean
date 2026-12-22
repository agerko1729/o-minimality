module

public import Speissegger.SphereCycles.Local

@[expose] public section

/-!
# Intrinsic joint analyticity along the path suffices

Regularity is required at the two ends of the reference path.
The interior may encounter zeros of the limiting field.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {V : A × Space → Space} {P : Set A} {a : A} {γ : ℝ → Space} {n : Space} {M : Gauge}

def PathAnalytic (V : A × Space → Space) (a : A) (γ : ℝ → Space) :=
  ∀ t ∈ Icc 0 1, ∃ m ∈ globe, γ t ∈ visible m ∧
    AnalyticAt ℝ (fun z : A × Plane => V (z.1,paint m z.2)) (a,read m (γ t))

theorem PathAnalytic.extended (h : PathAnalytic V a γ) (t : ℝ) (ht : t ∈ Icc 0 1) :
    AnalyticAt ℝ (extend V) (a,γ t) := by
  obtain ⟨n,hn,hpn,hV⟩ := h t ht
  have hp := hpn.1
  have hb : AnalyticAt ℝ (fun q : Space => read n (radial q)) (γ t) :=
    (analytic_read hn hpn).comp_of_eq (analytic_radial hp) (radial_eq hp)
  have hc : AnalyticAt ℝ (fun w : A × Space => (w.1,read n (radial w.2))) (a,γ t) :=
    analyticAt_fst.prod (hb.comp_of_eq analyticAt_snd rfl)
  refine (hV.comp_of_eq hc (by simp [radial_eq hp])).congr ?_
  filter_upwards [(continuous_snd.tendsto (a,γ t)).eventually (radial_visible hpn)] with z hz
  exact congrArg (fun v => V (z.1,v)) (paint_read hn hz)

theorem PathAnalytic.in_chart (h : PathAnalytic V a γ) (hn : n ∈ globe)
    (hv : MapsTo γ (Icc 0 1) (visible n)) (t : ℝ) (ht : t ∈ Icc 0 1) :
    AnalyticAt ℝ (single n V) (a,read n (γ t)) := by
  have he : single n V = single n (extend V) := by
    funext ⟨b,z⟩
    exact congrFun (Sphere.Itinerary.chart_agree (fun _ hz => (extend_eq V b hz).symm) hn) z
  rw [he]
  exact analytic_single hn (hv ht) (h.extended t ht)

variable [FiniteDimensional ℝ A]

theorem analytic_local (hM : M.Compatible) (hp : Definable sourceAtoms P)
    (ht : ∀ a ∈ P, Tangent (field V a)) (ha : a ∈ P)
    (hg : DefMap sourceAtoms (Icc 0 1) γ) (hc : ContinuousOn γ (Icc 0 1))
    (hv : PathAnalytic V a γ) (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) :
    LocalWithin P M V a γ := by
  have hs : MapsTo γ (Icc 0 1) globe := by
    intro t hi
    obtain ⟨_,_,hk,_⟩ := hv t hi
    exact hk.1
  obtain ⟨n,hn,hm⟩ := curve_visible hg hs
  have h₀ (t : ℝ) (hi : t ∈ Icc 0 1) (hk : V (a,γ t) ≠ 0) :
      single n V (a,read n (γ t)) ≠ 0 := by
    change chartField n (field V a) (read n (γ t)) ≠ 0
    rw [chart_regular (ht a ha) hn,paint_read hn (hm hi)]
    exact hk
  obtain ⟨B,hB,hb,d,hd,hcut⟩ := Frechet.analytic_local (V := single n V)
    (M.chart_compatible hM hn) ((read_named n).comp hg (fun _ _ => mem_univ _)) (read_cont hn hm hc)
    (hv.in_chart hn hm) (h₀ 0 (left_mem_Icc.mpr zero_le_one) hx) (h₀ 1 (right_mem_Icc.mpr zero_le_one) hy)
  exact within_of_chart hp ht hM hn hc hm (mem_nhdsWithin_of_mem_nhds hB) hb hd (fun S hS => (hcut S hS).1)

end Speissegger.SphereCycles
