module

public import Speissegger.COne.SphereDomain
public import Speissegger.COne.Unique
public import Speissegger.Recovery.SphereGraphs

@[expose] public section

/-!
# Uniqueness in physical spherical time

Two compact regular arcs miss a common pole. Compare
them in its stereographic plane without changing time.
-/

noncomputable section
open Set Dulac DulacOmin
open Speissegger.Sphere Speissegger.Sphere.Itinerary

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {X : Space → Space} {H K : Set Space} {u v : ℝ → Space} {s t T : ℝ}

theorem agree_until (htan : Tangent X) (hr : ∀ n ∈ globe, Regular (chartField n X))
    (hu : Segment X H u s t) (hv : Segment X K v s T) (he : u s = v s) :
    EqOn u v (Icc s (min t T)) := by
  have hc : IsClosed (v '' Icc s T) := (isCompact_Icc.image_of_continuousOn
    (show ContinuousOn v (Icc s T) from fun r h => (hv.deriv r h).continuousAt.continuousWithinAt)).isClosed
  have hsub : ¬ globe ⊆ v '' Icc s T := by
    obtain ⟨p,hp,_,hmiss⟩ := hv.misses isClosed_empty (fun h => h north_mem)
    exact fun h => hmiss (h hp)
  obtain ⟨p,hp,hv',hu'⟩ := hu.misses hc hsub
  obtain ⟨n,hn,rfl⟩ := exists_frame hp
  have h₁ := read_segment hn htan hu hu'
  have h₂ := read_segment hn htan hv hv'
  let U := fun r => read n (u r)
  let V := fun r => read n (v r)
  let J := Icc s (min t T)
  have hJ₁ : J ⊆ Icc s t := Icc_subset_Icc_right (min_le_left ..)
  have hJ₂ : J ⊆ Icc s T := Icc_subset_Icc_right (min_le_right ..)
  have hf (r) (h : r ∈ J) : Solution (chartField n X) U r :=
    ⟨h₁.deriv _ (hJ₁ h),hr n hn _ (h₁.regular _ (hJ₁ h))⟩
  have hg (r) (h : r ∈ J) : Solution (chartField n X) V r :=
    ⟨h₂.deriv _ (hJ₂ h),hr n hn _ (h₂.regular _ (hJ₂ h))⟩
  have hsol := Solution.unique hf hg (congrArg (read n) he)
  intro r h
  have hU : paint n (U r) = u r := paint_read hn ⟨hu.surface (hJ₁ h),fun k => hu' ⟨r,hJ₁ h,k⟩⟩
  have hV : paint n (V r) = v r := paint_read hn ⟨hv.surface (hJ₂ h),fun k => hv' ⟨r,hJ₂ h,k⟩⟩
  exact hU.symm.trans ((congrArg (paint n) (hsol h)).trans hV)

variable {A : Type} {a : A} {V : A × Space → Space} {S : Set (A × Space)}
  {E : Set (A × Pair)} {bs : List (Block A)}

theorem firstGraph_unique (htan : Tangent (fun z => V (a,z)))
    (hr : ∀ n ∈ globe, Regular (chartField n (fun z => V (a,z)))) {F : Set (A × Pair)}
    {cs : List (Block A)} {x y z : Space}
    (h : (a,x,y) ∈ firstGraph V E bs S) (k : (a,x,z) ∈ firstGraph V F cs S) : y = z := by
  obtain ⟨_,hy,T,u,hu,h₀,h₁,_,ha⟩ := h
  obtain ⟨_,hz,U,v,hv,k₀,k₁,_,ka⟩ := k
  have he := agree_until htan hr hu hv (h₀.trans k₀.symm)
    (right_mem_Icc.mpr (le_min hu.lt.le hv.lt.le))
  rcases lt_trichotomy T U with hl | rfl | hr
  · rw [min_eq_left hl.le,h₁] at he
    exact (ka _ ⟨hu.lt,hl⟩ (he ▸ hy)).elim
  · simpa only [min_self,h₁,k₁] using he
  rw [min_eq_right hr.le,k₁] at he
  exact (ha _ ⟨hv.lt,hr⟩ (he.symm ▸ hz)).elim

end Speissegger.COne.Spherical
