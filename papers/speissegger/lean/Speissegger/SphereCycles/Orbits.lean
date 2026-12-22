module

public import Speissegger.SphereCycles.Thin

@[expose] public section

/-!
# Periodicity and isolation in the sphere

Competitors in the isolation test must lie on the sphere. Reading
a compact orbit which misses a pole and painting it back preserve
both properties and physical time.
-/

noncomputable section
open Set Filter Topology Dulac
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

def Orbit (X : Space → Space) (C : Set Space) := IsPeriodicOrbit X C ∧ C ⊆ globe

def Limit (X : Space → Space) (C : Set Space) :=
  Orbit X C ∧ ∃ U : Set Space, IsOpen U ∧ C ⊆ U ∧ ∀ D, Orbit X D → D ⊆ U → D = C

variable {X : Space → Space} {C D : Set Space} {E : Set Plane} {n : Space}

theorem paint_continuous (n : Space) : Continuous (paint n) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (analytic_reflect analyticAt_const (analytic_embed analyticAt_id)).continuousAt

theorem paint_injective (hn : n ∈ globe) : Function.Injective (paint n) :=
  Function.LeftInverse.injective (read_paint hn)

theorem image_read (hn : n ∈ globe) (hv : C ⊆ visible n) : paint n '' (read n '' C) = C := by
  refine Subset.antisymm ?_ (fun z hz => ⟨_,mem_image_of_mem _ hz,paint_read hn (hv hz)⟩)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rwa [paint_read hn (hv hx)]

theorem image_paint (hn : n ∈ globe) (E : Set Plane) : read n '' (paint n '' E) = E := by
  refine Subset.antisymm ?_ (fun z hz => ⟨_,mem_image_of_mem _ hz,read_paint hn z⟩)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rwa [read_paint hn]

theorem Orbit.thin (h : Orbit X C) : Thin C := orbit_thin h.1 h.2

theorem Orbit.visible (h : Orbit X C) (hp : pole n ∉ C) : C ⊆ visible n :=
  fun _ hz => ⟨h.2 hz,fun he => hp (he ▸ hz)⟩

theorem Orbit.read (h : Orbit X C) (hn : n ∈ globe) (hp : pole n ∉ C) :
    IsPeriodicOrbit (chartField n X) (Sphere.read n '' C) := by
  have hs := h.visible hp
  obtain ⟨γ,hγ,⟨T,hT,hper⟩,⟨s,t,hne⟩,rfl⟩ := h.1
  have hv (t) := hs (mem_range_self t)
  refine ⟨Sphere.read n ∘ γ,fun t => read_deriv hn (hγ t) (hv t),
    ⟨T,hT,fun t => congrArg (Sphere.read n) (hper t)⟩,⟨s,t,?_⟩,range_comp _ _⟩
  intro h
  exact hne ((paint_read hn (hv s)).symm.trans ((congrArg (paint n) h).trans (paint_read hn (hv t))))

theorem paint_orbit (ht : Tangent X) (hn : n ∈ globe) (h : IsPeriodicOrbit (chartField n X) E) :
    Orbit X (paint n '' E) := by
  refine ⟨?_,by rintro _ ⟨z,_,rfl⟩; exact (paint_visible hn z).1⟩
  obtain ⟨γ,hγ,⟨T,hT,hper⟩,⟨s,t,hne⟩,rfl⟩ := h
  exact ⟨paint n ∘ γ,fun t => paint_deriv hn ht (hγ t),
    ⟨T,hT,fun t => congrArg (paint n) (hper t)⟩,⟨s,t,fun h => hne (paint_injective hn h)⟩,range_comp _ _⟩

theorem Orbit.unique (h : Orbit X C) (hd : Orbit X D) (hm : (C ∩ D).Nonempty)
    (hr : ∀ n ∈ globe, LocallyLipschitz (chartField n X)) : C = D := by
  obtain ⟨n,hn,hp⟩ := (h.thin.union h.1.isCompact.isClosed hd.thin).miss
  have h₁ : pole n ∉ C := fun k => hp (.inl k)
  have h₂ : pole n ∉ D := fun k => hp (.inr k)
  obtain ⟨z,hz,hw⟩ := hm
  have he := (h.read hn h₁).eq_of_meet (hd.read hn h₂) (hr n hn)
    ⟨_,mem_image_of_mem _ hz,mem_image_of_mem _ hw⟩
  rw [← image_read hn (h.visible h₁),← image_read hn (hd.visible h₂),he]

theorem Limit.read (h : Limit X C) (ht : Tangent X) (hn : n ∈ globe) (hp : pole n ∉ C) :
    IsLimitCycle (chartField n X) (Sphere.read n '' C) := by
  obtain ⟨h,U,ho,hs,hu⟩ := h
  refine ⟨h.read hn hp,paint n ⁻¹' U,ho.preimage (paint_continuous n),?_,fun D hD hsub => ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    change paint n (Sphere.read n z) ∈ U
    rw [paint_read hn (h.visible hp hz)]
    exact hs hz
  have he := hu _ (paint_orbit ht hn hD) (image_subset_iff.mpr hsub)
  rw [← he,image_paint hn]

theorem paint_limit (ht : Tangent X) (hn : n ∈ globe) (h : IsLimitCycle (chartField n X) E) :
    Limit X (paint n '' E) := by
  obtain ⟨h,U,ho,hs,hu⟩ := h
  let W := (read n ⁻¹' U) \ {pole n}
  refine ⟨paint_orbit ht hn h,interior W,isOpen_interior,?_,fun D hD hsub => ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hv := paint_visible hn z
    have hh : read n (paint n z) ∈ U := by rw [read_paint hn]; exact hs hz
    exact mem_interior_iff_mem_nhds.mpr (inter_mem ((read_continuousAt hn hv) (ho.mem_nhds hh))
      (isOpen_compl_singleton.mem_nhds hv.2))
  have hm : D ⊆ W := hsub.trans interior_subset
  have hp : pole n ∉ D := fun k => (hm k).2 rfl
  have he := hu _ (hD.read hn hp) (show read n '' D ⊆ U from image_subset_iff.mpr (fun _ h => (hm h).1))
  rw [← image_read hn (hD.visible hp),he]

end Speissegger.SphereCycles
