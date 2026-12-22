module

public import Speissegger.Recovery.Change
public import DulacOmin.ReturnChain

@[expose] public section

/-!
# Transporting a return segment and its finite certificate

The entire physical segment is in the unit square. Every certified
leg in the new coordinates projects to a physical leg with the same
axis and time. A preconnected section in the square pulls back to a
preconnected section.
-/

noncomputable section
open Set Dulac Hilbert16 DulacOmin DulacOmin.Returns

namespace Speissegger.Recovery

set_option autoImplicit false

variable {R : ℝ} {X Y : Plane → Plane} {H : Set Plane} {γ : ℝ → Plane}
  {s t : ℝ} {x y : Plane}

theorem direct_injective (hR : 1 < R) : Function.Injective (direct R) := by
  intro x y h
  exact Prod.ext ((squash_mono hR).injective (congrArg Prod.fst h))
    ((squash_mono hR).injective (congrArg Prod.snd h))

theorem inverse_continuousAt (hR : 1 < R) (hx : x ∈ Metric.ball 0 1) : ContinuousAt (inverse R) x := by
  obtain ⟨h₁,h₂⟩ := (mem_plane_ball _ _).mp hx
  exact ((unsquash_deriv hR h₁).continuousAt.comp continuousAt_fst).prodMk
    ((unsquash_deriv hR h₂).continuousAt.comp continuousAt_snd)

theorem preconnected_pull (hR : 1 < R) (hc : IsPreconnected H) (hs : H ⊆ Metric.ball 0 1) :
    IsPreconnected (direct R ⁻¹' H) := by
  have he : direct R ⁻¹' H = inverse R '' H := by
    ext x
    constructor
    · intro hx
      exact ⟨direct R x,hx,direct_injective hR (direct_inverse hR (hs hx))⟩
    rintro ⟨y,hy,rfl⟩
    change direct R (inverse R y) ∈ H
    rwa [direct_inverse hR (hs hy)]
  rw [he]
  exact hc.image _ fun _ hx => (inverse_continuousAt hR (hs hx)).continuousWithinAt

theorem divided_zero (hR : 1 < R) (z v : Plane) : divided R z v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hx : v.1/speed R z.1 = 0 := congrArg Prod.fst h
    have hy : v.2/speed R z.2 = 0 := congrArg Prod.snd h
    exact Prod.ext ((div_eq_zero_iff.mp hx).resolve_right (speed_pos hR _).ne')
      ((div_eq_zero_iff.mp hy).resolve_right (speed_pos hR _).ne')
  rintro rfl
  simp [divided]

theorem pull_segment (hR : 1 < R) (he : ∀ z, Y z = divided R z (X (direct R z)))
    (h : Segment X H γ s t) (hs : MapsTo γ (Icc s t) (Metric.ball 0 1)) :
    Segment Y (direct R ⁻¹' H) (fun u => inverse R (γ u)) s t := by
  have hu (u) (hu : u ∈ Icc s t) : Y (inverse R (γ u)) = divided R (inverse R (γ u)) (X (γ u)) := by
    rw [he,direct_inverse hR (hs hu)]
  refine ⟨h.lt,?_,?_,?_⟩
  · intro u hv
    rw [hu u hv]
    exact inverse_deriv hR (h.deriv _ hv) (hs hv)
  · intro u hv
    rw [hu u hv,ne_eq,divided_zero hR]
    exact h.regular _ hv
  intro u hv
  change direct R (inverse R (γ u)) ∈ H
  rw [direct_inverse hR (hs (Ioo_subset_Icc_self hv))]
  exact h.inside u hv

theorem project_leg (hR : 1 < R) (he : ∀ z, Y z = divided R z (X (direct R z)))
    (h : Leg Y (direct R ⁻¹' H) x y) : Leg X H (direct R x) (direct R y) := by
  obtain ⟨i,t,γ,ht,hx,hy,hu⟩ := h
  refine ⟨i,t,fun s => direct R (γ s),ht,congrArg _ hx,congrArg _ hy,?_⟩
  intro s hs
  obtain ⟨hd,hm,hn⟩ := hu s hs
  rw [he] at hd hn
  refine ⟨direct_deriv hR hd,?_,?_⟩
  · rcases hm with hm | hm | hm
    · exact .inl hm
    · exact .inr (.inl (congrArg _ hm))
    exact .inr (.inr (congrArg _ hm))
  intro hz
  apply hn
  cases i
  · change (X (direct R (γ s))).2 = 0 at hz
    change (X (direct R (γ s))).2/speed R (γ s).2 = 0
    rw [hz,zero_div]
  change (X (direct R (γ s))).1 = 0 at hz
  change (X (direct R (γ s))).1/speed R (γ s).1 = 0
  rw [hz,zero_div]

theorem project_chain (hR : 1 < R) (he : ∀ z, Y z = divided R z (X (direct R z)))
    {n : ℕ} (h : Chain Y (direct R ⁻¹' H) n x y) : Chain X H n (direct R x) (direct R y) := by
  induction n generalizing x y with
  | zero => exact project_leg hR he h
  | succ n ih =>
    rcases h with h | ⟨z,hz,h,k⟩
    · exact .inl (ih h)
    exact .inr ⟨direct R z,hz,ih h,ih k⟩

end Speissegger.Recovery
