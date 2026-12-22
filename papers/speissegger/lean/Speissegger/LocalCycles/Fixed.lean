module

public import Speissegger.LocalCycles.Question
public import Speissegger.CycleAnswer.Fields

@[expose] public section

/-!
# Fixed-point detection with the full section

Only endpoints must lie on the section. The open part stays in
the chosen set minus the whole section. No connectedness of the
intersection of those two sets is needed.
-/

noncomputable section
open Set Filter Topology DulacOmin.Returns
open Dulac (IsPeriodicOrbit IsLimitCycle)
namespace Speissegger.LocalCycles
open Question
open Cycles (Section periodicWithin Separate)

set_option autoImplicit false

def stays (X : Plane → Plane) (S H : Set Plane) (x y : Plane) :=
  x ∈ H ∧ y ∈ H ∧ Travel X (H \ S) x y

def atSection (X : Plane → Plane) (S H : Set Plane) (u v : ℝ) :=
  ∃ x ∈ S, ∃ y ∈ S, x.1 = u ∧ y.1 = v ∧ stays X S H x y

variable {X : Plane → Plane} {S H : Set Plane} {x : Plane} {u : ℝ}

theorem closed_iff (hX : ContDiff ℝ 1 X) (hS : Section X S) (hx : x ∈ S) :
    stays X S H x x ↔ periodicWithin X H x x := by
  constructor
  · rintro ⟨hh,_,T,η,h,h₀,h₁⟩
    have hc : Cycles.Circuit X H x η T := by
      refine ⟨⟨h.lt,h.deriv,h.regular,?_⟩,hh,h₀,h₁⟩
      exact fun t ht => ⟨(h.inside t ht).1,fun he => (h.inside t ht).2 (he.symm ▸ hx)⟩
    exact ⟨_,hc.orbit,hc.maps.image_subset,hc.starts,hc.starts⟩
  rintro ⟨C,hC,hc,hm,_⟩
  obtain ⟨T,η,h,he⟩ := Cycles.represents_global hX C hC hc x hm
  exact ⟨hc hm,hc hm,T,η,h.travel hx (he.symm ▸ hS.single hX hC),h.start,h.stop⟩

theorem fixed_iff (hX : ContDiff ℝ 1 X) (hS : Section X S) :
    atSection X S H u u ↔ ∃ x ∈ S, x.1 = u ∧ periodicWithin X H x x := by
  constructor
  · rintro ⟨x,hx,y,hy,he,hf,h⟩
    have : x = y := hS.project hx hy (he.trans hf.symm)
    subst y
    exact ⟨x,hx,he,(closed_iff hX hS hx).mp h⟩
  rintro ⟨x,hx,he,h⟩
  exact ⟨x,hx,x,hx,he,he,(closed_iff hX hS hx).mpr h⟩

theorem separate_iff (hX : ContDiff ℝ 1 X) (hS : Section X S) (hx : x ∈ S) :
    (∀ᶠ v in 𝓝 x.1, atSection X S H v v → v = x.1) ↔ Separate X H S x := by
  constructor
  · intro h
    filter_upwards [h] with v hv
    intro z hz he hp
    exact hS.project hz hx (he.trans (hv ((fixed_iff hX hS).mpr ⟨z,hz,he,hp⟩)))
  intro h
  filter_upwards [h] with v hv
  intro hh
  obtain ⟨z,hz,he,hp⟩ := (fixed_iff hX hS).mp hh
  exact he.symm.trans (congrArg Prod.fst (hv z hz he hp))

theorem isolated_iff (ha : AnalyticOnNhd ℝ X univ) (hS : Section X S) (ho : IsOpen H) :
    (atSection X S H u u ∧ ∀ᶠ v in 𝓝 u, atSection X S H v v → v = u) ↔
      ∃ x ∈ S, x.1 = u ∧ ∃ C, IsLimitCycle X C ∧ C ⊆ H ∧ x ∈ C := by
  have hX : ContDiff ℝ 1 X := contDiff_iff_contDiffAt.mpr fun z => (ha z (mem_univ _)).contDiffAt
  have hj {C x} (hc : IsPeriodicOrbit X C) (hs : C ⊆ H) (hm : x ∈ C) (hx : x ∈ S) :=
    Cycles.separate_iff ho (ha.mono (subset_univ _)) (Cycles.represents_global hX)
      (Cycles.unique_global hX.locallyLipschitz) hS (fun _ h _ => hS.single hX h) hc hs hm hx
  constructor
  · rintro ⟨h,hi⟩
    obtain ⟨x,hx,rfl,C,hc,hs,hm,_⟩ := (fixed_iff hX hS).mp h
    exact ⟨x,hx,rfl,C,(hj hc hs hm hx).mp ((separate_iff hX hS hx).mp hi),hs,hm⟩
  rintro ⟨x,hx,rfl,C,hc,hs,hm⟩
  exact ⟨(fixed_iff hX hS).mpr ⟨x,hx,rfl,C,hc.1,hs,hm,hm⟩,
    (separate_iff hX hS hx).mpr ((hj hc.1 hs hm hx).mpr hc)⟩

end Speissegger.LocalCycles
