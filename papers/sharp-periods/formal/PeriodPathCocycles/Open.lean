module

public import PeriodPathCocycles.Contract
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Local primitives agreeing on an open cover determine every path period
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


open Filter
open scoped Topology

def In (s : Set X) (p : Arc X) := ∀ t,p t ∈ s
def On (s : Set X) (u : Arc X → G) (v : X → G) :=
  ∀ p, In s p → u p=v (p 1)-v (p 0)

theorem short {t : I} {s : Set I} (h : s ∈ 𝓝 t) : ∀ᶠ x in 𝓝 t,JoinedIn s t x := by
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp h
  let V := I ∩ Metric.ball t.val r
  have k : t.val ∈ V := ⟨t.property,Metric.mem_ball_self hr⟩
  have a : IsPathConnected V :=
    ((convex_Icc (0:ℝ) 1).inter (convex_ball t.val r)).isPathConnected ⟨_,k⟩
  filter_upwards [Metric.ball_mem_nhds t hr] with x hx
  obtain ⟨γ,hγ⟩ := a.joinedIn _ k _ ⟨x.property,hx⟩
  let δ : Path t x :=
    ⟨⟨fun y => ⟨γ y,(hγ y).1⟩,γ.continuous.subtype_mk _⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩
  exact ⟨δ,fun y => b (hγ y).2⟩

theorem Closed.locally {u : Arc X → G} (h : Closed u) (v : X → G) (p : Arc X)
    (e : ∀ t,∃ s ∈ 𝓝 t,∀ a : Arc I, In s a → u (p.comp a)=v (p (a 1))-v (p (a 0))) :
    u p=v (p 1)-v (p 0) := by
  obtain ⟨f,hf⟩ := h.interval p
  have k : IsLocallyConstant (fun t => f t-v (p t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨s,hs,g⟩ := e t
    filter_upwards [short hs] with y a
    obtain ⟨γ,hγ⟩ := a
    have u := (hf γ.toContinuousMap).symm.trans (g _ hγ)
    change f (γ 1)-f (γ 0)=v (p (γ 1))-v (p (γ 0)) at u
    rw [γ.source,γ.target] at u
    exact sub_eq_sub_iff_sub_eq_sub.mp u
  have e := k.apply_eq_of_preconnectedSpace 1 0
  exact (hf (.id I)).trans (sub_eq_sub_iff_sub_eq_sub.mp e)

theorem Closed.cover {u : Arc X → G} (h : Closed u) {s : Set X} {v : X → G}
    (e : ∀ x ∈ s,∃ r ∈ 𝓝 x, On (r ∩ s) u v) : On s u v := by
  intro p hp
  apply h.locally
  intro t
  obtain ⟨r,hr,hv⟩ := e (p t) (hp t)
  exact ⟨p ⁻¹' r,p.continuous.continuousAt hr,fun a ha => hv _ (fun i => ⟨ha i,hp _⟩)⟩


end SharpPeriods.PathCocycles
