module

public import PeriodSpecializationCategory.Restriction

@[expose] public section

/-!
# Horizontal isomorphisms are base changes by the identity map
-/

namespace SharpPeriods.SpecializationCategory

open CategoryTheory Limits SpecializationModules SpecializationCycles SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Horizontal equivalence of differential modules
-/

section Iso

variable {A : Type} [CommRing A] [Algebra ℂ A] (P Q : Differential A)

structure Isomorphism where
  map : P.sections ≃ₗ[A] Q.sections
  horizontal : ∀ v x, map (P.connection.apply v x) = Q.connection.apply v (map x)

namespace Isomorphism
variable {P Q} (H : Isomorphism P Q)

def symm : Isomorphism Q P where
  map := H.map.symm
  horizontal v x := by
    apply H.map.injective
    rw [H.horizontal,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def model {n r : ℕ} {S : Forms A n r} (M : Model P S) : Model Q S where
  basis := M.basis.map H.map
  equation v j := by
    simp only [Module.Basis.map_apply,← H.horizontal,M.equation,map_sum,map_smul]

end Isomorphism

variable {k : ℕ} (F : Frame ℂ A (Fin k))

theorem coordinates : Variation.Coordinates F.u F.dual where
  dual i j := by rw [F.acts]; by_cases he : i = j <;> simp [he]
  span := F.span

theorem expression (x : P.sections) (d : Derivation ℂ A A) :
    P.connection.apply d x = ∑ i, d (F.u i) • P.connection.apply (F.dual i) x := by
  let c : Derivation ℂ A A →ₗ[A] P.sections :=
    { toFun v := P.connection.apply v x
      map_add' _ _ := by rw [map_add,AddMonoidHom.add_apply]
      map_smul' _ _ := by rw [map_smul,AddMonoidHom.smul_apply]; rfl }
  change c d = _
  conv_lhs => rw [expand (coordinates F) d]
  simp only [map_sum,map_smul]
  rfl

end Iso

/-!
## Uniqueness of the differential action after base change
-/

section Unique

open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  {P : Differential A} {Q T : Differential B}

section Tower
variable [Algebra A B] [Module A Q.sections] [Module A T.sections]
  [IsScalarTower A B Q.sections] [IsScalarTower A B T.sections]
  (H : Change P Q) (I : Change P T)

def identify := H.base.equiv.symm.trans I.base.equiv

theorem identify_map (x : P.sections) : identify H I (H.map x) = I.map x := by
  have he := H.base.equiv_tmul (1:B) x
  rw [one_smul] at he
  rw [← he,identify,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,IsBaseChange.equiv_tmul,one_smul]

def isomorphism {k : ℕ} (F : Frame ℂ A (Fin k)) : Isomorphism Q T where
  map := identify H I
  horizontal v y := by
    induction y using H.base.inductionOn with
    | tmul x =>
      rw [identify_map,H.horizontal x k _ _ (expression P F x),I.horizontal x k _ _ (expression P F x)]
      simp only [map_sum,map_smul,identify_map]
    | smul s y h => rw [Q.connection.leibniz,map_add,map_smul,map_smul,map_smul,h,T.connection.leibniz]
    | add x y h h' => simp only [map_add,h,h']

end Tower

theorem unique {k : ℕ} (F : Frame ℂ A (Fin k)) {f : A →ₐ[ℂ] B}
    (h : Pullback f P Q) (i : Pullback f P T) : Nonempty (Isomorphism Q T) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Module A Q.sections := Module.compHom Q.sections f.toRingHom
  let : Module A T.sections := Module.compHom T.sections f.toRingHom
  have : IsScalarTower A B Q.sections := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A B T.sections := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨H : Change P Q⟩ := h
  obtain ⟨I : Change P T⟩ := i
  exact ⟨isomorphism H I F⟩

end Unique

/-!
## Horizontal isomorphisms are base changes by the identity map
-/

section Identity

variable {A : Type} [CommRing A] [Algebra ℂ A] {P Q : Differential A} (h : Isomorphism P Q)

def Isomorphism.change : Change P Q where
  map := h.map.toLinearMap
  base := IsBaseChange.of_equiv ((TensorProduct.lid A P.sections).trans h.map) (by simp)
  horizontal x n u w hw v := by
    change Q.connection.apply v (h.map x) = ∑ i, v (u i) • h.map (w i)
    simp only [← h.horizontal,hw,map_sum,map_smul]

include h in
theorem Isomorphism.pullback : Pullback (AlgHom.id ℂ A) P Q := ⟨h.change⟩

end Identity

end
end SharpPeriods.SpecializationCategory
