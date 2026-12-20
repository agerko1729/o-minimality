module

public import PeriodMonodromyDegree.Exact

@[expose] public section

/-!
# Lefschetz lifts in the subspace and strictness on both filtrations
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


structure Exact (N : End ℂ V) (W M : Flag ℂ V) (A : Submodule ℂ V) : Prop where
  compatible : Compatible W M A
  reach : ∀ (i : ℤ) (r : ℕ),∀ y∈A⊓(W i⊓M (i-r)),∃ x∈A⊓(W i⊓M (i+r)),
    (N^r) x-y∈(A⊓W (i-1))⊔(A⊓M (i-r-1))

include h q in
theorem exact_of_le (b : weight W A≤weight M A) : Exact N W M A := by
  obtain ⟨g,t⟩ := (comparison h q).2 b
  refine ⟨g,fun i r y hy => ?_⟩
  have p : y∈X (i-r) i := ⟨⟨hy.1,hy.2.2⟩,Submodule.mem_sup_right hy.2.1⟩
  obtain ⟨x,hx,d⟩ := (lefschetz h q i r).2 (t i r).ge y p
  rw [←g] at hx
  obtain ⟨u,hu,v,hv,e'⟩ := Submodule.mem_sup.mp hx
  refine ⟨v,⟨hv.1.1,hv.2,hv.1.2⟩,?_⟩
  rw [sup_comm,←g.distribute h.relative]
  refine ⟨A.sub_mem (stable_power q _ hv.1.1) hy.1,?_⟩
  have n := move_power h.move r hu.2
  rw [show i+(r:ℤ)-1-2*r=i-r-1 by omega] at n
  rw [←e',map_add] at d
  have j := (M (i-r-1)⊔W (i-1)).sub_mem d.2 (Submodule.mem_sup_left n)
  rw [add_sub_assoc ((N^r) u) ((N^r) v) y,add_sub_cancel_left] at j
  exact j

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem bounded_comap (f : E →ₗ[ℂ] V) (u : Injective f) (m : Bounded W) :
    Bounded (fun k => (W k).comap f) := by
  obtain ⟨i,a⟩ := m.first
  obtain ⟨j,b⟩ := m.last
  refine ⟨fun _ _ d => Submodule.comap_mono (m.mono d),⟨i,?_⟩,⟨j,?_⟩⟩
  · simp [a,LinearMap.ker_eq_bot.mpr u]
  simp [b]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem bounded_map (f : V →ₗ[ℂ] E) (u : Surjective f) (m : Bounded W) :
    Bounded (fun k => (W k).map f) := by
  obtain ⟨i,a⟩ := m.first
  obtain ⟨j,b⟩ := m.last
  refine ⟨fun _ _ d => Submodule.map_mono (m.mono d),⟨i,?_⟩,⟨j,?_⟩⟩
  · simp [a]
  simp [b,LinearMap.range_eq_top.mpr u]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem powers {U : End ℂ E} (f : V →ₗ[ℂ] E) (x : ∀ v,f (N v)=U (f v)) (r : ℕ) (v : V) :
    f ((N^r) v)=(U^r) (f v) := by
  induction r with
  | zero => simp
  | succ r t => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,x,t]


end SharpPeriods.MonodromyDegree
