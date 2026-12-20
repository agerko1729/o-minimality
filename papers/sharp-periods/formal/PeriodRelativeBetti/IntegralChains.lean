module

public import PeriodRelativeBetti.Scalars
public import PeriodCycles.Small

@[expose] public section

/-!
# Integral singular chains and their inclusion in complex chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory Cycles
open Cycles.Chains (Simp)
open scoped Classical

namespace IntegralChains

abbrev V (α : Type) := α →₀ ℤ
abbrev Chain (X : Type) [TopologicalSpace X] (n : ℕ) := V (Simp X n)

variable {α β M : Type} [AddCommGroup M] [Module ℤ M]

def atom (i : α) : V α := Finsupp.single i 1

def scalar : V α →ₗ[ℤ] Chains.Free α := Finsupp.linearCombination ℤ Chains.atom

@[simp] theorem atom_eq (i : α) : scalar (atom i) = Chains.atom i := by simp [scalar,atom]

theorem ext_atoms {f g : V α →ₗ[ℤ] M} (h : ∀ i, f (atom i) = g (atom i)) : f = g := by
  refine Finsupp.lhom_ext (fun i c => ?_)
  rw [← Finsupp.smul_single_one,map_zsmul,map_zsmul]
  exact congrArg (c • ·) (h i)

theorem value (c : V α) (i : α) : scalar c i = (c i : ℂ) := by
  let v : ℤ →ₗ[ℤ] ℂ := (Int.castAddHom ℂ).toIntLinearMap
  have h : (Finsupp.lapply i).comp scalar = v.comp (Finsupp.lapply i) := by
    refine ext_atoms fun j => ?_
    simp [LinearMap.comp_apply,Chains.atom,atom,scalar,Finsupp.single_apply,v]
  exact LinearMap.congr_fun h c

theorem injective : Function.Injective (scalar (α := α)) := by
  intro x y he
  ext i
  apply Int.cast_injective (α := ℂ)
  rw [← value,← value,he]

abbrev supports (S : Set α) := Finsupp.supported ℤ ℤ S

theorem scalar_support (c : V α) : (scalar c).support = c.support := by
  ext i
  simp [value]

theorem supports_iff {S : Set α} {c : V α} : scalar c ∈ Chains.supports S ↔ c ∈ supports S := by
  change (↑(scalar c).support : Set α) ⊆ S ↔ _
  rw [scalar_support]
  rfl

def push (g : α → β) : V α →ₗ[ℤ] V β := Finsupp.lmapDomain ℤ ℤ g

@[simp] theorem push_atom (g : α → β) (i : α) : push g (atom i) = atom (g i) := by simp [push,atom]

theorem push_eq (g : α → β) (c : V α) : scalar (push g c) = Chains.push g (scalar c) := by
  have h : scalar.comp (push g) = ((Chains.push g).restrictScalars ℤ).comp scalar :=
    ext_atoms fun i => by simp
  exact LinearMap.congr_fun h c

theorem push_range (g : α → β) : (push g).range = supports (range g) := by
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    rw [← supports_iff,push_eq,← Chains.push_range]
    exact ⟨_,rfl⟩
  intro c hc
  rw [← c.sum_single]
  refine Submodule.sum_mem _ fun i hi => ?_
  obtain ⟨u,hu⟩ := hc hi
  exact ⟨Finsupp.single u (c i),by simp [push,hu]⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

def mapping (f : C(X,Y)) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n := push (f.comp ·)

theorem mapping_eq (f : C(X,Y)) (c : Chain X n) : scalar (mapping f n c) = Chains.mapping f n (scalar c) :=
  push_eq _ _

theorem mapping_range (A : Set X) (n : ℕ) :
    (mapping (Chains.incl A) n).range = supports (Chains.within A n) := by
  rw [mapping,push_range,← Chains.within_range]

theorem mapping_injective (f : C(X,Y)) (h : Function.Injective f) (n : ℕ) :
    Function.Injective (mapping f n) := by
  intro a b e
  apply injective
  apply Chains.map_injective f h n
  rw [← mapping_eq,← mapping_eq,e]

def boundary (X : Type) [TopologicalSpace X] (n : ℕ) : Chain X (n+1) →ₗ[ℤ] Chain X n :=
  Finsupp.linearCombination ℤ fun σ => ∑ i, (-1:ℤ)^i.val • atom (Chains.face σ i)

@[simp] theorem bdry_atom (σ : Simp X (n+1)) :
    boundary X n (atom σ) = ∑ i, (-1:ℤ)^i.val • atom (Chains.face σ i) := by
  simp [boundary,atom]

theorem bdry_eq (c : Chain X (n+1)) : scalar (boundary X n c) = Chains.boundary X n (scalar c) := by
  have h : scalar.comp (boundary X n) = ((Chains.boundary X n).restrictScalars ℤ).comp scalar := by
    refine ext_atoms fun i => ?_
    simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,bdry_atom,map_sum,map_smul,atom_eq,
      Chains.boundary_atom,Chains.sign,← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact LinearMap.congr_fun h c

theorem bdry_map (f : C(X,Y)) (c : Chain X (n+1)) :
    boundary Y n (mapping f (n+1) c) = mapping f n (boundary X n c) := by
  apply injective
  rw [bdry_eq,mapping_eq,Chains.boundary_mapping,← bdry_eq,← mapping_eq]

@[simp] theorem squared (c : Chain X (n+2)) : boundary X n (boundary X (n+1) c) = 0 := by
  apply injective
  rw [bdry_eq,bdry_eq,Chains.boundary_squared,map_zero]

end IntegralChains

end SharpPeriods.RelativeBetti
