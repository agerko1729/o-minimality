module

public import PeriodMonodromyDegree.Comparison

@[expose] public section

/-!
# Strictness of the two weight filtrations on subspaces and quotients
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


omit [FiniteDimensional ℂ V] in
theorem Compatible.distribute (a : Compatible W M A) (m : Bounded M) (i k : ℤ) :
    A⊓(M k⊔W i)=(A⊓M k)⊔(A⊓W i) := by
  let D' := M k⊔W i
  let Q := (A⊓M k)⊔(A⊓W i)
  have g (n : ℕ) : (A⊓M (k+n))⊓D'≤Q := by
    induction n with
    | zero => simp only [Nat.cast_zero,add_zero];exact inf_le_left.trans le_sup_left
    | succ n ih =>
      intro x hx
      have t : k+↑(n+1)-1=k+(n:ℤ) := by omega
      have j : x∈X (k+(n+1:ℕ)) i :=
        ⟨hx.1,(sup_le_sup_right (m.mono (by omega)) _) hx.2⟩
      rw [←a,joint,t] at j
      obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp j
      have p : u∈D' := by
        rw [←add_sub_cancel_right u v,e]
        exact D'.sub_mem hx.2 (Submodule.mem_sup_right hv.2)
      rw [←e]
      exact Q.add_mem (ih ⟨hu,p⟩) (Submodule.mem_sup_right ⟨hv.1.1,hv.2⟩)
  obtain ⟨l,hl⟩ := m.last
  have p := g (l-k).toNat
  rw [top_unique (hl.ge.trans (m.mono (by omega))),inf_top_eq] at p
  exact le_antisymm p (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem Compatible.map (f : V →ₗ[ℂ] E) (a : Compatible W M f.ker) (m : Bounded M) (i k : ℤ) :
    (W i⊓M k).map f=(W i).map f⊓(M k).map f := by
  refine le_antisymm (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)) ?_
  rintro v ⟨⟨x,hx,t⟩,⟨y,hy,u⟩⟩
  have b : y-x∈f.ker⊓(M k⊔W i) := by
    refine ⟨?_,?_⟩
    · change f (y-x)=0;rw [map_sub,t,u,sub_self]
    rw [sub_eq_add_neg];exact Submodule.add_mem_sup hy ((W i).neg_mem hx)
  rw [a.distribute m] at b
  obtain ⟨z,hz,p,hp,e⟩ := Submodule.mem_sup.mp b
  refine ⟨x+p,⟨(W i).add_mem hx hp.2,?_⟩,?_⟩
  · rw [show x+p=y-z by linear_combination (norm:=abel) e]
    exact (M k).sub_mem hy hz.2
  rw [map_add,t,LinearMap.mem_ker.mp hp.1,add_zero]


end SharpPeriods.MonodromyDegree
