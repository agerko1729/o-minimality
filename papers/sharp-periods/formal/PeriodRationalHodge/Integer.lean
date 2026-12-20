module

public import PeriodMixedGlobal

@[expose] public section

/-!
# Complexifying a finite presentation of an additive subgroup
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}

def integers (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] Vec n := AddMonoidHom.toIntLinearMap {
  toFun := intVector
  map_zero' := by ext; simp [intVector]
  map_add' := by intros; ext; simp [intVector] }

theorem integers_unit (i : Fin n) :
    integers n (Pi.basisFun ℤ (Fin n) i) = Pi.basisFun ℂ (Fin n) i := by
  rw [Pi.basisFun_apply,Pi.basisFun_apply]
  funext j
  change (((Pi.single i 1 : Fin n → ℤ) j) : ℂ) = (Pi.single i 1 : Vec n) j
  by_cases h : i = j <;> simp [h]

def sample (f : Vec n →ₗ[ℂ] V) : (Fin n → ℤ) →ₗ[ℤ] V :=
  f.toAddMonoidHom.toIntLinearMap.comp (integers n)

variable (g : (Fin n → ℤ) →ₗ[ℤ] V)

def extend := (Pi.basisFun ℂ (Fin n)).constr ℂ (fun i => g (Pi.basisFun ℤ (Fin n) i))

theorem extends_eq : sample (extend g) = g := by
  apply (Pi.basisFun ℤ (Fin n)).ext
  intro i
  change extend g (integers n (Pi.basisFun ℤ (Fin n) i)) = _
  rw [integers_unit,extend,Basis.constr_basis]

theorem span_sample (p : Vec n →ₗ[ℂ] V) : Submodule.span ℂ (range (sample p)) = p.range := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨u,rfl⟩; exact ⟨_,rfl⟩)
  rw [← Submodule.map_top,← (Pi.basisFun ℂ (Fin n)).span_eq,Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨Pi.basisFun ℤ (Fin n) i,congrArg p (integers_unit i)⟩

end SharpPeriods.RationalHodge
