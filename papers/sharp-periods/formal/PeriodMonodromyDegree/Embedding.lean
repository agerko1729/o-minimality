module

public import PeriodMonodromyDegree.Restriction

@[expose] public section

/-!
# Relative monodromy on a subrepresentation with the inherited weights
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
variable {W M A} {N : End ℂ V} (h : Relative N W M) (q : MapsTo N A A)
local notation "X" => layer W M A
local notation "μ" => mixedRank W M A


variable (f : E →ₗ[ℂ] V) {U : End ℂ E} (e : Injective f) (t : ∀ x,f (U x)=N (f x))

include e in
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem lift_sum {x : E} (b : f x∈(f.range⊓C)⊔(f.range⊓D)) : x∈C.comap f⊔D.comap f := by
  obtain ⟨_,⟨⟨v,rfl⟩,hv⟩,_,⟨⟨w,rfl⟩,hw⟩,p⟩ := Submodule.mem_sup.mp b
  rw [←map_add] at p
  rw [←e p]
  exact Submodule.add_mem_sup hv hw

include h e t in
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem embedding (s : Exact N W M f.range) :
    Relative U (fun k => (W k).comap f) (fun k => (M k).comap f) := by
  refine ⟨bounded_comap f e h.weights,bounded_comap f e h.relative,fun k x hx => ?_,fun k x hx => ?_,
    fun i r x hx p => ?_,fun i r y hy => ?_⟩
  · change f (U x)∈W k;rw [t];exact h.stable k hx
  · change f (U x)∈M (k-2);rw [t];exact h.move k hx
  · have j : (N^r) (f x)∈W (i-1)⊔M (i-r-1) := by
      rw [←powers f t]
      obtain ⟨a,ha,b,hb,u⟩ := Submodule.mem_sup.mp p
      rw [←u,map_add];exact Submodule.add_mem_sup ha hb
    have v := h.injective i r (f x) hx j
    apply lift_sum f e
    rw [sup_comm,←s.compatible.distribute h.relative,sup_comm]
    exact ⟨⟨x,rfl⟩,v⟩
  obtain ⟨_,⟨⟨x,rfl⟩,u⟩,p⟩ := s.reach i r (f y) ⟨⟨y,rfl⟩,hy⟩
  exact ⟨x,u,lift_sum f e (by rw [map_sub,powers f t];exact p)⟩


end SharpPeriods.MonodromyDegree
