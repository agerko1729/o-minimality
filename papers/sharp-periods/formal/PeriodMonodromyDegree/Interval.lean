module

public import PeriodMonodromyDegree.Layer

@[expose] public section

/-!
# From one-sided injectivity to a Lefschetz isomorphism
-/

noncomputable section

namespace SharpPeriods.MonodromyDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}
open FiltrationDegree (rank weight delta degree Ends mono equality)
open KashiwaraGlue (Relative stable_power move_power represent by_sub)
variable (W M : Flag ℂ V) (A : Submodule ℂ V)

variable {A} {J L : Submodule ℂ E} (f : V →ₗ[ℂ] E)

theorem interval (e : A≤B) (d : J≤L) (u : MapsTo f B L) (m : MapsTo f A J)
    (b : ∀ x∈B,f x∈J → x∈A) :
    dim B-dim A≤dim L-dim J ∧
    (dim L-dim J≤dim B-dim A → ∀ y∈L,∃ x∈B,f x-y∈J) := by
  let g := J.mkQ.comp f
  have q : B⊓g.ker=A := by
    rw [show g.ker=J.comap f by rw [LinearMap.ker_comp,Submodule.ker_mkQ]]
    exact le_antisymm (fun _ h => b _ h.1 h.2) (le_inf e m)
  have t : B.map g≤L.map J.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨f x,u hx,rfl⟩
  have l := KashiwaraNumbers.nullity g B
  rw [q] at l
  have j := KashiwaraNumbers.nullity J.mkQ L
  rw [Submodule.ker_mkQ,inf_eq_right.mpr d] at j
  have s := mono t
  refine ⟨by omega,fun h y hy => ?_⟩
  have n := equality t (by omega)
  obtain ⟨x,hx,k⟩ := n.ge (show J.mkQ y∈L.map J.mkQ from ⟨_,hy,rfl⟩)
  refine ⟨x,hx,?_⟩
  rw [←Submodule.ker_mkQ J,LinearMap.mem_ker,map_sub]
  exact sub_eq_zero.mpr k


end SharpPeriods.MonodromyDegree
