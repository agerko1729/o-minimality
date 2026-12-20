module

public import PeriodKashiwaraLimit.Strict

@[expose] public section

/-!
# Filtered injectivity above the centers of the preceding weight grades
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

def Reflects (N : Module.End ℂ V) (M : ℤ → Submodule ℂ V) (r : ℕ) (k : ℤ) :=
  ∀ j,k<j → ∀ x∈M j,(N^r) x∈M (j-2*r-1) → x∈M (j-1)

include h a w f
theorem preimage {k : ℤ} (inj : Reflects N M r k) (n : ℤ) {x : V}
    (hx : x∈M n) (he : (N^r) x∈X.flag s (p-r) ⊔ M (k-2*r)) : x∈X.flag s p ⊔ M k := by
  by_cases b : k≤n
  swap
  · exact Submodule.mem_sup_right (a (le_of_not_ge b) hx)
  induction n,b using Int.leInduction generalizing x with
  | base => exact Submodule.mem_sup_right hx
  | succ j hj ih =>
    have v : (N^r) x∈X.flag s (p-r) ⊔ M (j+1-2*r-1) :=
      (sup_le_sup_left (a (show k-2*r≤j+1-2*r-1 by omega)) (X.flag s (p-r))) he
    obtain ⟨u,hu,ht⟩ := exact_grade h a w f r s p _ hx v
    have hk := inj (j+1) (by omega) _ ((M (j+1)).sub_mem hx hu.2) ht
    rw [add_sub_cancel_right] at hk
    have b : (N^r) (x-u)∈X.flag s (p-r) ⊔ M (k-2*r) := by
      rw [map_sub]
      exact Submodule.sub_mem _ he (Submodule.mem_sup_left (f.pow s r _ hu.1))
    rw [← sub_add_cancel x u]
    exact Submodule.add_mem _ (ih hk b) (Submodule.mem_sup_left hu.1)


end SharpPeriods.KashiwaraLimit
