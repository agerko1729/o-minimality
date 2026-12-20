module

public import PeriodHodgeSystem.Change

@[expose] public section

/-!
# Orthogonal Hodge decomposition on a weight quotient
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n d : ℕ}

/-- The Hermitian polarization, with the constant sign chosen at
the lowest Hodge index. No coordinates or projectors are given. -/
structure Pure (V : Type*) [AddCommGroup V] [Module ℂ V] (n : ℕ) where
  Q : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V
  herm : ∀ x y, star (Q x y) = Q y x
  H : Fin (n+1) → Submodule ℂ V
  spans : ⨆ i, H i = ⊤
  orthogonal : ∀ i j, i ≠ j → ∀ x ∈ H i, ∀ y ∈ H j, Q x y = 0
  sign : ∀ i, ∀ v ∈ H i, v ≠ 0 → 0 < (parity i.val : ℂ) * Q v v

namespace Pure
variable (D : Pure V n)

abbrev Parts := ∀ i, D.H i

def sum : D.Parts →ₗ[ℂ] V where
  toFun a := ∑ i, (a i).val
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.smul_sum ..).symm

theorem single (i) (a : D.H i) : D.sum (Pi.single i a) = a.val := by
  change ∑ j, ((Pi.single i a : D.Parts) j).val = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

theorem onto : Surjective D.sum := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← D.spans]
  exact iSup_le fun i x hx => ⟨_, D.single i ⟨x,hx⟩⟩

theorem paired (i : Fin (n+1)) (a : D.H i) (b : D.Parts) :
    D.Q a (D.sum b) = D.Q a (b i) := by
  change D.Q a (∑ j, (b j).val) = _
  rw [map_sum,Finset.sum_eq_single i]
  · exact fun j _ hj => D.orthogonal i j hj.symm _ a.property _ (b j).property
  · simp

theorem inj : Injective D.sum := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro b hb
  funext i
  apply Subtype.ext
  by_contra hn
  have h := D.sign i _ (b i).property hn
  rw [← D.paired i (b i) b,hb,map_zero,mul_zero] at h
  exact lt_irrefl _ h

def total := LinearEquiv.ofBijective D.sum ⟨D.inj,D.onto⟩

theorem pairing (a b : D.Parts) : D.Q (D.total a) (D.total b) = ∑ i, D.Q (a i) (b i) := by
  change D.Q (∑ i, (a i).val) (D.sum b) = _
  rw [map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => D.paired i (a i) b

end Pure

end SharpPeriods.Hodge.Decomposition
