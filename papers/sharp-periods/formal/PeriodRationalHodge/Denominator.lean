module

public import PeriodRationalHodge.Naturality

@[expose] public section

/-!
# Clearing the denominators of a rational pairing on a full lattice
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}

def ZC : Submodule ℤ ℂ := (Int.castRingHom ℂ).toAddMonoidHom.toIntLinearMap.range

theorem common {α : Type} [Fintype α] (p : α → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, n • (p i : ℂ) ∈ ZC := by
  refine ⟨∏ i, (p i).den,Finset.prod_pos fun i _ => (p i).den_pos,fun i => ?_⟩
  obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem (fun j => (p j).den) (Finset.mem_univ i)
  have h : (p i).den • (p i : ℂ) ∈ ZC := by
    use (p i).num
    change ((p i).num : ℂ) = _
    rw [nsmul_eq_mul,Rat.cast_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (p i).den_pos.ne')]
  rw [ha,mul_comm,mul_smul]
  exact ZC.toAddSubgroup.nsmul_mem h a

theorem all_values (B : Vec n ≃ₗ[ℂ] V) (f : Dual ℂ V) (a : ℕ)
    (hf : ∀ i, a • f (B (integers n (Pi.basisFun ℤ (Fin n) i))) ∈ ZC) (u : Fin n → ℤ) :
    a • f (B (intVector u)) ∈ ZC := by
  let F := a • sample (f.comp B.toLinearMap)
  have e : ⊤ ≤ ZC.comap F := by
    rw [← (Pi.basisFun ℤ (Fin n)).span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf i)
  exact e (Submodule.mem_top : u ∈ ⊤)

def IntegralForm (L : Set V) (F : V →ₗ[ℂ] Dual ℂ V) (a : ℕ) :=
  ∀ v ∈ L, ∀ w ∈ L, a • F v w ∈ ZC

theorem denominator (h : Full L) (F : V →ₗ[ℂ] Dual ℂ V)
    (q : ∀ v ∈ L, ∀ w ∈ L, ∃ c : ℚ, F v w = (c : ℂ)) :
    ∃ a : ℕ, 0 < a ∧ IntegralForm L F a := by
  obtain ⟨n,B,rfl⟩ := h
  let b := fun i => B (integers n (Pi.basisFun ℤ (Fin n) i))
  have e (i : Fin n × Fin n) : ∃ c : ℚ, F (b i.1) (b i.2) = (c : ℂ) :=
    q _ ⟨_,rfl⟩ _ ⟨_,rfl⟩
  choose p hp using e
  obtain ⟨a,ha,hi⟩ := common p
  refine ⟨a,ha,?_⟩
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  refine all_values B (F.flip (B (intVector v))) a (fun i => ?_) u
  refine all_values B (F (b i)) a (fun j => ?_) v
  exact (hp (i,j)).symm ▸ hi (i,j)

end SharpPeriods.RationalHodge
