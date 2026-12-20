module

public import PeriodKashiwaraLimit.Shift

@[expose] public section

/-!
# Strictness with the Tate shift on a single monodromy grade
-/

noncomputable section

namespace SharpPeriods.KashiwaraLimit

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]


variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
variable (h : ∀ k,Opposed X M k) (a : Monotone M)
  (w : Shift N M 2) (f : Horizontal X N) (r : ℕ) (s : Bool) (p : ℤ)

theorem separate {k : ℤ} (e : Opposed X M k) {x : V}
    (hx : x∈X.flag (!s) (k+1-p) ⊓ M k) (g : x∈X.flag s p ⊔ M (k-1))
    (b : M (k-1)≤M k) : x∈M (k-1) := by
  obtain ⟨y,hy,z,hz,u⟩ := Submodule.mem_sup.mp g
  have m : y∈M k := by rw [← add_sub_cancel_right y z,u];exact (M k).sub_mem hx.2 (b hz)
  have t : y+ -x∈M (k-1) := by rw [← u,show y+ -(y+z)= -z by abel];exact (M _).neg_mem hz
  rw [← u]
  exact (M _).add_mem (e.disjoint s p y ⟨hy,m⟩ _ (Submodule.neg_mem _ hx) t) hz

include h a w f
theorem exact_grade (k : ℤ) {x : V} (hx : x∈M k)
    (he : (N^r) x∈X.flag s (p-r) ⊔ M (k-2*r-1)) :
    ∃ y∈X.flag s p ⊓ M k,(N^r) (x-y)∈M (k-2*r-1) := by
  obtain ⟨b,hb,z,hz,rfl⟩ := Submodule.mem_sup.mp ((h k).spans s p hx)
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hb
  have y : (N^r) z∈M (k-2*r-1) := by
    rw [show k-2*(r:ℤ)-1=k-1-2*r by omega]
    exact w.pow r _ hz
  let L := X.flag s (p-r) ⊔ M (k-2*r-1)
  have e : (N^r) v∈L := by
    have a₁ : (N^r) u∈L := Submodule.mem_sup_left (f.pow s r _ hu.1)
    have a₂ : (N^r) z∈L := Submodule.mem_sup_right y
    rw [map_add,map_add] at he
    convert L.sub_mem (L.sub_mem he a₂) a₁ using 1
    abel
  have j : (N^r) v∈X.flag (!s) (k-2*r+1-(p-r)) ⊓ M (k-2*r) := by
    rw [show k-2*(r:ℤ)+1-(p-r)=k+1-p-r by omega]
    exact ⟨f.pow (!s) r _ hv.1,w.pow r _ hv.2⟩
  refine ⟨u,hu,?_⟩
  rw [show u+v+z-u=v+z by abel,map_add]
  exact (M _).add_mem (separate s (p-r) (h _) j e (a (by omega))) y


end SharpPeriods.KashiwaraLimit
