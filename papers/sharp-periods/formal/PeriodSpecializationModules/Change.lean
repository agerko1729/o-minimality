module

public import PeriodSpecializationModules.Model

@[expose] public section

/-!
# Transferring a free system along a tensor pullback
-/

namespace SharpPeriods.SpecializationModules

open FormalConnection SharpPeriods.Lattice SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Algebraic base change respecting the connection on sections
-/

section Change

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (P : Differential A) (Q : Differential B) [Algebra A B] [IsScalarTower ℂ A B]
  [Module A Q.sections] [IsScalarTower A B Q.sections]

/-- An expression for the connection of x as a sum of wᵢ duᵢ
continues to hold on base change. The map on modules induces an
isomorphism after tensoring with the target ring. -/
structure Change where
  map : P.sections →ₗ[A] Q.sections
  base : IsBaseChange B map
  horizontal : ∀ (x : P.sections) (n : ℕ) (u : Fin n → A) (w : Fin n → P.sections),
    (∀ d, P.connection.apply d x = ∑ i, d (u i) • w i) →
    ∀ v, Q.connection.apply v (map x) = ∑ i, v (algebraMap A B (u i)) • map (w i)

variable {P Q} (T : Change P Q) {n r : ℕ} {S : Forms A n r} (M : Model P S)

def Change.basis : Module.Basis (Fin r) B Q.sections :=
  (M.basis.baseChange B).map T.base.equiv

omit [IsScalarTower ℂ A B] in
theorem Change.basis_apply (j : Fin r) : T.basis M j = T.map (M.basis j) := by
  rw [basis,Module.Basis.map_apply,Module.Basis.baseChange_apply,IsBaseChange.equiv_tmul,one_smul]

def Change.model : Model Q (S.pull (IsScalarTower.toAlgHom ℂ A B)) where
  basis := T.basis M
  equation v j := by
    let w : Fin n → P.sections := fun i => ∑ l, S.Y i j l • M.basis l
    have he (d : Derivation ℂ A A) : P.connection.apply d (M.basis j) = ∑ i, d (S.u i) • w i := by
      simp only [M.equation,Forms.matrix,w,Finset.sum_smul,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
    simp only [T.basis_apply]
    rw [T.horizontal _ _ _ _ he v]
    have hm (i : Fin n) : T.map (w i) = ∑ l, algebraMap A B (S.Y i j l) • T.map (M.basis l) := by
      simp only [w,map_sum,map_smul,IsScalarTower.algebraMap_smul]
    simp only [hm,Forms.matrix,Forms.pull,IsScalarTower.toAlgHom_apply,Finset.sum_smul,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]

end Change

/-!
## Transferring a free system along a tensor pullback
-/

section Moves

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (f : A →ₐ[ℂ] B) (P : Differential A) (Q : Differential B)

def Pullback : Prop :=
  letI := f.toRingHom.toAlgebra
  letI := Module.compHom Q.sections f.toRingHom
  haveI : IsScalarTower A B Q.sections := .of_algebraMap_smul fun _ _ => rfl
  Nonempty (Change P Q)

variable {P Q f}

theorem Pullback.model (h : Pullback f P Q) {n r : ℕ} {S : Forms A n r} (M : Model P S) :
    Nonempty (Model Q (S.pull f)) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Module A Q.sections := Module.compHom Q.sections f.toRingHom
  have : IsScalarTower ℂ A B := .of_algebraMap_eq fun x => (f.commutes x).symm
  have : IsScalarTower A B Q.sections := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨T : Change P Q⟩ := h
  exact ⟨T.model M⟩

end Moves

end
end SharpPeriods.SpecializationModules
