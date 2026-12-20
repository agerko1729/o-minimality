module

public import PeriodSaitoNearby.Scalar
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-!
# The projector to unipotent nearby cycles commutes with rational comparison
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Function Set Module
open Module.End (maxGenEigenspace)
open scoped Classical
set_option autoImplicit false
variable {K V L E : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Field L] [AddCommGroup E] [Module L E] [FiniteDimensional L E] (A : End K V) (B : End L E)


abbrev fixed := maxGenEigenspace A 1
abbrev away := ⨅ n:ℕ,((A-1)^n).range

omit [FiniteDimensional K V] in
theorem mem (x : V) : x∈fixed A ↔ ∃ n:ℕ,((A-1)^n) x=0 := by
  simp only [fixed,End.mem_maxGenEigenspace,one_smul]

theorem split : IsCompl (fixed A) (away A) := by
  have e : fixed A=⨆ n:ℕ,((A-1)^n).ker := by
    apply le_antisymm
    · intro x hx
      obtain ⟨n,t⟩ := (mem A x).mp hx
      exact Submodule.mem_iSup_of_mem n t
    exact iSup_le fun n x hx => (mem A x).mpr ⟨n,hx⟩
  rw [e]
  exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow (A-1)

def part := (fixed A).projection _ (split A)
theorem self {x : V} (hx : x∈fixed A) : part A x=x :=
  Submodule.projection_apply_of_mem_left (split A) hx
theorem zero {x : V} (hx : x∈away A) : part A x=0 :=
  Submodule.projection_apply_of_mem_right (split A) hx
theorem belongs (x : V) : part A x∈fixed A := Submodule.projection_apply_mem (split A) x
theorem image : (part A).range=fixed A :=
  le_antisymm (fun _ ⟨x,t⟩ => t ▸ belongs A x) (fun x a => ⟨x,self A a⟩)

variable (f : V →+ E) (t : ∀ x,B (f x)=f (A x))
include t
omit [FiniteDimensional K V] [FiniteDimensional L E] in
theorem powers (n : ℕ) (x : V) : ((B-1)^n) (f x)=f (((A-1)^n) x) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ',End.mul_apply,ih,LinearMap.sub_apply,End.one_apply,t,map_sub]

omit [FiniteDimensional K V] [FiniteDimensional L E] in
theorem sends : MapsTo f (fixed A) (fixed B) := by
  intro x hx
  obtain ⟨n,u⟩ := (mem A x).mp hx
  exact (mem B _).mpr ⟨n,by rw [powers A B f t,u,map_zero]⟩

theorem natural (x : V) : part B (f x)=f (part A x) := by
  have y : x∈fixed A ⊔ away A := by rw [(split A).sup_eq_top];exact Submodule.mem_top
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp y
  have h : f w∈away B := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    obtain ⟨u,e⟩ := (Submodule.mem_iInf _).mp hw n
    exact ⟨f u,by rw [powers A B f t,e]⟩
  rw [map_add,map_add,map_add,self A hv,zero A hw,self B (sends A B f t hv),zero B h,add_zero,add_zero]


end SharpPeriods.SaitoInvariant
