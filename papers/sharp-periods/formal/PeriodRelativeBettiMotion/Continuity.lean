module

public import Mathlib.Topology.Constructions
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Continuity of an unordered family of finite sets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter
open scoped Topology Classical

variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

/-- Upper and lower continuity in the Vietoris topology. The
empty configuration and collisions of points are allowed. -/
structure Tracks (A : B → Finset X) : Prop where
  upper : ∀ b (P : X → Prop), (∀ x ∈ A b, ∀ᶠ y in 𝓝 x, P y) → ∀ᶠ c in 𝓝 b, ∀ y ∈ A c, P y
  lower : ∀ b x, x ∈ A b → ∀ (P : X → Prop), (∀ᶠ y in 𝓝 x, P y) → ∀ᶠ c in 𝓝 b, ∃ y ∈ A c, P y

namespace Tracks

variable {A : B → Finset X} (h : Tracks A)

include h

theorem comp {g : Y → B} (hg : Continuous g) : Tracks (fun y => A (g y)) where
  upper _ _ e := hg.continuousAt.eventually (h.upper _ _ e)
  lower _ _ hx _ e := hg.continuousAt.eventually (h.lower _ _ hx _ e)

theorem every {b : B} {P : B → X → Prop}
    (e : ∀ x ∈ A b, ∀ᶠ y in 𝓝 (b,x), P y.1 y.2) :
    ∀ᶠ c in 𝓝 b, ∀ y ∈ A c, P c y := by
  have ee (x : ↥(A b)) : ∃ s ∈ 𝓝 b, ∃ t ∈ 𝓝 x.val, ∀ c ∈ s, ∀ y ∈ t, P c y := by
    obtain ⟨s,hs,t,ht,he⟩ := mem_nhds_prod_iff.mp (e x.val x.2)
    exact ⟨s,hs,t,ht,fun c hc y hy => he (a := (c,y)) ⟨hc,hy⟩⟩
  choose s hs t ht he using ee
  have hu := h.upper b (fun y => ∃ x, y ∈ t x) (fun x hx =>
    (show ∀ᶠ y in 𝓝 x, y ∈ t ⟨x,hx⟩ from ht ⟨x,hx⟩).mono fun _ hy => ⟨_,hy⟩)
  have hh : ∀ᶠ c in 𝓝 b, ∀ x, c ∈ s x := eventually_all.mpr hs
  filter_upwards [hu,hh] with c hc hs y hy
  obtain ⟨x,hx⟩ := hc y hy
  exact he x c (hs x) y hx

theorem some {b : B} {P : B → X → Prop} {x : X} (hx : x ∈ A b)
    (e : ∀ᶠ y in 𝓝 (b,x), P y.1 y.2) : ∀ᶠ c in 𝓝 b, ∃ y ∈ A c, P c y := by
  obtain ⟨s,hs,t,ht,he⟩ := mem_nhds_prod_iff.mp e
  filter_upwards [hs,h.lower b x hx (· ∈ t) ht] with c hc hh
  obtain ⟨y,hy,hyt⟩ := hh
  exact ⟨y,hy,he (a := (c,y)) ⟨hc,hyt⟩⟩

theorem image [DecidableEq Y] {g : B × X → Y} (hg : Continuous g) :
    Tracks (fun b => (A b).image (fun x => g (b,x))) where
  upper b P e := by
    have hh := h.every (b := b) (P := fun c x => P (g (c,x))) (fun x hx =>
      hg.continuousAt.eventually (e _ (Finset.mem_image_of_mem _ hx)))
    filter_upwards [hh] with c hc y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hc x hx
  lower b y hy P e := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hh := h.some (P := fun c z => P (g (c,z))) hx (hg.continuousAt.eventually e)
    filter_upwards [hh] with c hc
    obtain ⟨z,hz,hp⟩ := hc
    exact ⟨_,Finset.mem_image_of_mem _ hz,hp⟩

end Tracks

end SharpPeriods.RelativeBetti.Motion
