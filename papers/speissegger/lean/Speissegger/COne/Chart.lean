module

public import Speissegger.COne.Pullback
public import Speissegger.COne.Exact

@[expose] public section

/-! # Exact planar comparisons in any one stereographic chart -/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly DulacOmin
open Speissegger.Sphere

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} {V : A × Space → Space} {a : A} {B : Set A} {n x : Space}

def single (n : Space) (V : A × Space → Space) (w : A × Plane) :=
  chartField n (fun p => V (w.1,p)) w.2

theorem single_eq (hn : n ∈ globe) :
    single n V = projected univ V ∘ parameterMap (fun a : A => (a,n)) := by
  funext ⟨a,z⟩
  exact (congrFun (projected_eq (mem_univ a) hn) z).symm

theorem single_nonzero (h : Tangent (fun p => V (a,p))) (hn : n ∈ globe) (hx : x ∈ visible n)
    (hv : V (a,x) ≠ 0) : single n V (a,read n x) ≠ 0 := by
  rw [single,chart_regular h hn,paint_read hn hx]
  exact hv

variable [NormedAddCommGroup A]

theorem single_continuous (hn : n ∈ globe) (hx : x ∈ visible n)
    (hv : ContinuousWithinAt V (B ×ˢ globe) (a,x)) :
    ContinuousWithinAt (single n V) (Prod.fst ⁻¹' B) (a,read n x) := by
  let f := fun w : A × Plane => (w.1,paint n w.2)
  have he : f (a,read n x) = (a,x) := by dsimp [f]; rw [paint_read hn hx]
  have hp : Continuous (paint n) := continuous_iff_continuousAt.mpr fun _ =>
    (analytic_reflect analyticAt_const (analytic_embed analyticAt_id)).continuousAt
  have hf : Continuous f := continuous_fst.prodMk (hp.comp continuous_snd)
  have hs : MapsTo f (Prod.fst ⁻¹' B) (B ×ˢ globe) := fun w hw => ⟨hw,(paint_visible hn w.2).1⟩
  have hr : Continuous (reflect n) := continuous_iff_continuousAt.mpr fun _ =>
    (analytic_reflect analyticAt_const analyticAt_id).continuousAt
  have hu : Continuous (fun w : Plane × Space => velocity w.1 w.2) :=
    continuous_iff_continuousAt.mpr fun _ => (analytic_velocity analyticAt_fst analyticAt_snd).continuousAt
  have ht : ContinuousWithinAt (V ∘ f) (Prod.fst ⁻¹' B) (a,read n x) :=
    hv.comp_of_eq hf.continuousAt.continuousWithinAt hs he
  exact hu.continuousAt.comp_continuousWithinAt
    (continuousAt_snd.continuousWithinAt.prodMk (hr.continuousAt.comp_continuousWithinAt ht))

variable [NormedSpace ℝ A] [FiniteDimensional ℝ A] {M : Frechet.Gauge} {γ : ℝ → Space}

theorem ProjectedData.chart (h : ProjectedData V) (hn : n ∈ globe) :
    DefMap sourceAtoms univ (single n V) ∧ (∀ a, Regular (Frechet.field (single n V) a)) ∧
      Recovery.MonotoneFamily sourceAtoms (single n V) := by
  have hp : DefMap sourceAtoms univ (fun a : A => (a,n)) := DefMap.var.pair (DefMap.const n)
  rw [single_eq hn]
  exact ⟨(parameterMap_definable hp).map h.defined,fun a => h.regular (a,n),pull_monotone h.monotone hp⟩

theorem ProjectedData.exact_chart (h : ProjectedData V) (hn : n ∈ globe)
    (hb : Definable sourceAtoms B) (hM : M.Compatible)
    (hg : DefMap sourceAtoms (Icc 0 1) (read n ∘ γ)) (hc : ContinuousOn (read n ∘ γ) (Icc 0 1))
    (hxg : γ 0 ∈ visible n) (hyg : γ 1 ∈ visible n)
    (h₀ : ContinuousWithinAt V (B ×ˢ globe) (a,γ 0))
    (h₁ : ContinuousWithinAt V (B ×ˢ globe) (a,γ 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) :
    Planar.LocalWithin B M (single n V) a (read n ∘ γ) := by
  obtain ⟨hv,hr,hm⟩ := h.chart hn
  exact Planar.exact_local_within hm hr hv hb hM hg hc
    (single_continuous hn hxg h₀) (single_continuous hn hyg h₁)
    (single_nonzero (h.tangent a) hn hxg hx) (single_nonzero (h.tangent a) hn hyg hy)

end Speissegger.COne.Spherical
