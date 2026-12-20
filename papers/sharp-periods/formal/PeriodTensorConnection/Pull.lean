module

public import PeriodTensorConnection.Change

@[expose] public section

/-!
# Transport of the flat connection to the sections of a summand
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

variable {A B M V : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [AddCommGroup M] [Module A M] [AddCommGroup V] [Module B V]
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)
  (S : Split A M) (f : A →ₐ[ℂ] B)

variable {W : Type} [AddCommGroup W] [Module B W]
  (G : FormalConnection.Flat B W) (l : W ≃ₗ[B] V)

def conjugate : Derivation ℂ B B →ₗ[B] (V →+ V) where
  toFun δ := l.toLinearMap.toAddMonoidHom.comp
    ((G.apply δ).comp l.symm.toLinearMap.toAddMonoidHom)
  map_add' a b := by ext x; simp
  map_smul' a b := by ext x; simp

theorem conjugate_eq (δ : Derivation ℂ B B) (x : V) :
    conjugate G l δ x = l (G.apply δ (l.symm x)) := rfl

def move : FormalConnection.Flat B V where
  apply := conjugate G l
  leibniz δ c x := by
    simp only [conjugate_eq,map_smul,G.leibniz,map_add,LinearEquiv.apply_symm_apply]
  bracket t s q h a := by
    simp only [conjugate_eq,LinearEquiv.symm_apply_apply,G.bracket t s q h,map_sub]

variable {S f} (e : System S f V)

def System.Formula (H : FormalConnection.Flat B V) : Prop :=
  ∀ (δ : Derivation ℂ B B) x,
    H.apply δ (e.map x) = ∑ i, δ (f (D.x i)) • e.map (F.apply (D.component i) x)

theorem System.exists_flat : ∃ H, e.Formula D F H := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  obtain ⟨t,ht⟩ := System.change (show System S (IsScalarTower.toAlgHom ℂ A B) V from e)
  refine ⟨move (flat D F) t, fun δ x => ?_⟩
  change t ((flat D F).apply δ (t.symm (e.map x))) = _
  have h (w : M) : t (inc A B M w) = e.map w := ht w
  rw [← h,LinearEquiv.symm_apply_apply,formula]
  simp only [map_sum,map_smul,h]
  rfl

def System.flat : FormalConnection.Flat B V := (e.exists_flat D F).choose

theorem System.eq : e.Formula D F (e.flat D F) := (e.exists_flat D F).choose_spec

end SharpPeriods.TensorConnection
