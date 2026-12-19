module

public import PeriodSheaves.Modules
public import PeriodLocalization.Compatibility
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

/-!
# Localization of algebraic differential forms on overlaps of a projective atlas
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι A : Type} [LinearOrder ι] [CommRing A] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (T : Space A R)

theorem factor_unit (i j : Face ι) : IsUnit (T.res (left i j) (T.factor i j)) := by
  have he := T.factor_rule (left i j) j 1
  simp only [pow_one,one_mul] at he
  exact isUnit_of_dvd_unit ⟨_,he.trans (mul_comm _ _)⟩ (T.unit_factor _ _ (right i j))

theorem overlap (h : T.Localized) (i j : Face ι) :
    Localization.Localizes (T.res (left i j)) (Submonoid.powers (T.factor i j)) := by
  let f := T.res (left i j)
  let := Localization.action f
  refine IsLocalization.Away.mk _ (factor_unit T i j) (fun x => ?_) (fun x y he => ?_)
  · obtain ⟨n,z,hz⟩ := (h i j).1 x
    exact ⟨n,z,(mul_comm _ _).trans hz.symm⟩
  · have hh : f (x-y) = 0 := by rw [map_sub,show f x = f y from he,sub_self]
    obtain ⟨n,hn⟩ := (h i j).2 (x-y) hh
    rw [mul_sub,sub_eq_zero] at hn
    exact ⟨n,hn⟩

section Forms
variable {K P Q : Type} [CommRing K] [CommRing P] [CommRing Q] [Algebra K P] [Algebra K Q]
  (f : P →ₐ[K] Q) (u : P) (n : ℕ)

theorem forms_finite [Algebra.FiniteType K P] : Module.Finite P (DeRham.Omega K P n) :=
  Module.Finite.equiv (DeRham.exterior K P n).symm

theorem forms_local (h : Localization.Localizes f (Submonoid.powers u)) :
    (∀ x : DeRham.Omega K Q n, ∃ k : ℕ, ∃ y, DeRham.pull f n y = f u ^ k • x) ∧
    (∀ y : DeRham.Omega K P n, DeRham.pull f n y = 0 → ∃ k : ℕ, u ^ k • y = 0) := by
  let := Localization.action f
  have := Localization.tower f
  have : IsLocalization.Away u Q := h
  let g := Localization.linear K P Q n
  have : IsLocalizedModule (Submonoid.powers u) g := Localization.localized K P Q n _
  refine ⟨fun x => ?_,fun y hy => ?_⟩
  · obtain ⟨k,z,hz⟩ := IsLocalizedModule.Away.surj g u x
    refine ⟨k,z,?_⟩
    change g z = _
    rw [← hz,← map_pow]
    exact (IsScalarTower.algebraMap_smul Q _ _).symm
  · have he : g y = g 0 := (show g y = 0 from hy).trans (map_zero _).symm
    obtain ⟨k,hk⟩ := IsLocalizedModule.Away.exists_of_eq u he
    exact ⟨k,hk.trans (smul_zero _)⟩

end Forms

end SharpPeriods.Proj
