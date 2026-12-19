module

public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Compatible primitives in a surjective tower of exact complexes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Function

variable {R : Type*} [CommRing R] {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
  [∀ n, Module R (C n)] (d : ∀ n, C n →ₗ[R] C n) (f : ∀ n, C (n+1) →ₗ[R] C n)
  (hd : ∀ n, (d n).ker = (d n).range) (hf : ∀ n, Surjective (f n))
  (hc : ∀ n x, f n (d (n+1) x) = d n (f n x))

include hd hf hc in
theorem correct (n : ℕ) (x : C (n+1)) (hx : d (n+1) x = 0)
    (u : C n) (hu : d n u = f n x) :
    ∃ w, d (n+1) w = x ∧ f n w = u := by
  have hp : x ∈ (d (n+1)).range := by rw [← hd]; exact hx
  obtain ⟨v,hv⟩ := hp
  have hh : u - f n v ∈ (d n).range := by
    rw [← hd,LinearMap.mem_ker,map_sub,hu,← hc,hv,sub_self]
  obtain ⟨b,hb⟩ := hh
  obtain ⟨a,rfl⟩ := hf n b
  have hs : d (n+1) (d (n+1) a) = 0 := by
    rw [← LinearMap.mem_ker,hd]
    exact ⟨a,rfl⟩
  exact ⟨v + d (n+1) a,by rw [map_add,hv,hs,add_zero],by rw [map_add,hc,hb,add_sub_cancel]⟩

include hd hf hc in
theorem compatible (x : ∀ n, C n) (hx : ∀ n, d n (x n) = 0) (he : ∀ n, f n (x (n+1)) = x n) :
    ∃ w : ∀ n, C n, (∀ n, d n (w n) = x n) ∧ ∀ n, f n (w (n+1)) = w n := by
  have h₀ : x 0 ∈ (d 0).range := by rw [← hd]; exact hx _
  obtain ⟨u,hu⟩ := h₀
  let P (n : ℕ) := {w : C n // d n w = x n}
  have h (n : ℕ) (z : P n) : ∃ t : P (n+1), f n t.val = z.val := by
    obtain ⟨w,h₁,h₂⟩ := correct d f hd hf hc n _ (hx _) z.val (z.prop.trans (he n).symm)
    exact ⟨⟨w,h₁⟩,h₂⟩
  let w : ∀ n, P n := Nat.rec (motive := P) ⟨u,hu⟩ (fun n z => (h n z).choose)
  exact ⟨fun n => (w n).val,fun n => (w n).prop,fun n => (h n (w n)).choose_spec⟩

end SharpPeriods.Koszul
