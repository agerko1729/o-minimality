module

public import PeriodKashiwaraLimit.Strict

@[expose] public section

/-!
# Filtered surjectivity below a monodromy center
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

def Reaches (N : Module.End ℂ V) (M : ℤ → Submodule ℂ V) (t : ℤ) :=
  ∀ r : ℕ,∀ x∈M (t-r),∃ y∈M (t+r),x-(N^r) y∈M (t-r-1)

variable {t : ℤ}
include w in
theorem reaches (e : Reaches N M t) {k : ℤ} (hk : k+r≤t) {x : V} (hx : x∈M k) :
    ∃ y∈M (k+2*r),x-(N^r) y∈M (k-1) := by
  let u := (t-k-r).toNat
  have b : (u:ℤ)=t-k-r := by dsimp only [u];omega
  have j : t-(↑(r+u):ℤ)=k := by omega
  have i := e (r+u)
  rw [j] at i
  obtain ⟨v,hv,he⟩ := i x hx
  refine ⟨(N^u) v,?_,?_⟩
  · rw [show k+2*(r:ℤ)=(t+(r+u:ℕ))-2*u by omega]
    exact w.pow u _ hv
  simpa only [pow_add,Module.End.mul_apply] using he

include h a w f
theorem reach_grade (e : Reaches N M t) {k : ℤ} (hk : k+r≤t) {x : V} (hx : x∈X.flag s p ⊓ M k) :
    ∃ y∈X.flag s (p+r) ⊓ M (k+2*r),x-(N^r) y∈X.flag s p ⊓ M (k-1) := by
  obtain ⟨v,hv,he⟩ := reaches w r e hk hx.2
  have t : (N^r) v∈X.flag s (p+r-r) ⊔ M (k+2*r-2*r-1) := by
    simp only [add_sub_cancel_right]
    exact Submodule.mem_sup.mpr ⟨x,hx.1,_,(M _).neg_mem he,by abel⟩
  obtain ⟨y,hy,m⟩ := exact_grade h a w f r s (p+r) _ hv t
  rw [add_sub_cancel_right,map_sub] at m
  have n := f.pow s r _ hy.1
  rw [add_sub_cancel_right] at n
  refine ⟨y,hy,(X.flag s p).sub_mem hx.1 n,?_⟩
  have v := (M _).add_mem he m
  rw [sub_add_sub_cancel] at v
  exact v

theorem onto (e : Reaches N M t) {L : Submodule ℂ V} (start : ∃ b,M b≤L) (k : ℤ) (hk : k+r≤t)
    {x : V} (hx : x∈X.flag s p ⊓ M k) :
    ∃ y∈X.flag s (p+r) ⊓ M (k+2*r),x-(N^r) y∈L := by
  obtain ⟨b,hb⟩ := start
  by_cases q : b≤k
  swap
  · exact ⟨0,Submodule.zero_mem _,by simpa using hb (a (le_of_not_ge q) hx.2)⟩
  induction k,q using Int.leInduction generalizing x with
  | base => exact ⟨0,Submodule.zero_mem _,by simpa using hb hx.2⟩
  | succ j hj ih =>
    obtain ⟨v,hv,m⟩ := reach_grade h a w f r s p e hk hx
    rw [add_sub_cancel_right] at m
    obtain ⟨u,hu,n⟩ := ih (by omega) m
    refine ⟨v+u,Submodule.add_mem _ hv ⟨hu.1,a (by omega) hu.2⟩,?_⟩
    rwa [map_add,sub_add_eq_sub_sub]


end SharpPeriods.KashiwaraLimit
