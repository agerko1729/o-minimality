module

public import Speissegger.SphereCycles.Local
public import Speissegger.COne.Chart

@[expose] public section

/-! # Relative spherical cuts for fields regular off their zero sets -/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {P : Set A} {a : A} {γ : ℝ → Space} {M : Gauge}

theorem local_projected (h : COne.Spherical.ProjectedData V)
    (hM : M.Compatible) (hp : Definable sourceAtoms P)
    (hg : DefMap sourceAtoms (Icc 0 1) γ) (hc : ContinuousOn γ (Icc 0 1)) (hs : MapsTo γ (Icc 0 1) globe)
    (h₀ : ContinuousWithinAt V (P ×ˢ globe) (a,γ 0)) (h₁ : ContinuousWithinAt V (P ×ˢ globe) (a,γ 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) :
    LocalWithin P M V a γ := by
  obtain ⟨n,hn,hm⟩ := curve_visible hg hs
  obtain ⟨B,hB,_,hb,d,hd,hcut⟩ := h.exact_chart hn hp (M.chart_compatible hM hn)
    ((read_named n).comp hg (fun _ _ => mem_univ _)) (read_cont hn hm hc)
    (hm (left_mem_Icc.mpr zero_le_one)) (hm (right_mem_Icc.mpr zero_le_one)) h₀ h₁ hx hy
  exact within_of_chart hp (fun a _ => h.tangent a) hM hn hc hm hB hb hd (fun S hS => (hcut S hS).1)

end Speissegger.SphereCycles
