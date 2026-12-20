module

public import PeriodTensorConnection.System
public import PeriodApparentLattice.Theorem

@[expose] public section

/-!
# Base change of a differential lattice on a principal open
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} {F : FormalConnection.Flat B (Fin r → B)} {q : A}
  (E : ApparentLattice.Extension F q) [IsLocalization.Away q B]

theorem clears (w : Fin r → B) :
    ∃ (a : A) (x : E.lattice), IsUnit (algebraMap A B a) ∧ algebraMap A B a • w = x.val := by
  have := E.localizes
  obtain ⟨⟨x,a⟩,h⟩ := IsLocalizedModule.surj (Submonoid.powers q) E.lattice.subtype w
  exact ⟨a,x,IsLocalization.map_units B a,(IsScalarTower.algebraMap_smul B _ _).trans h⟩

variable {L V : Type} [CommRing L] [Algebra ℂ L] [AddCommGroup V] [Module L V]
  (g : B →ₐ[ℂ] L) (l : E.lattice →+ V)

theorem expand_map (hl : ∀ a x, l (a • x) = g (algebraMap A B a) • l x) :
    ∃ v : (Fin r → L) →ₗ[L] V, ∀ x : E.lattice, v (copy g (standard L r) x.val) = l x := by
  have := E.localizes
  let T := IsLocalizedModule.isBaseChange (Submonoid.powers q) B E.lattice.subtype
  let _ : Module B V := Module.compHom V g.toRingHom
  let _ : Module A V := Module.compHom V (algebraMap A B)
  have : IsScalarTower A B V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let j : E.lattice →ₗ[A] V := {l with map_smul' := hl}
  let k := (j.liftBaseChange B).comp T.equiv.symm.toLinearMap
  have hk (x : E.lattice) : k x.val = l x := by
    have he : T.equiv (1 ⊗ₜ[A] x) = x.val := by rw [IsBaseChange.equiv_tmul,one_smul]; rfl
    change j.liftBaseChange B (T.equiv.symm x.val) = _
    rw [← he,LinearEquiv.symm_apply_apply,LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  let u := (standard L r).constr L fun i => k (standard B r i)
  have hu (w : Fin r → B) : u (copy g (standard L r) w) = k w := by
    rw [← (standard B r).sum_repr w]
    simp only [map_sum,copy_smul,copy_standard,map_smul,u,Module.Basis.constr_basis]
    rfl
  exact ⟨u,fun x => (hu x.val).trans (hk x)⟩

theorem determines (u v : (Fin r → L) →ₗ[L] V)
    (hl : ∀ x : E.lattice, u (copy g (standard L r) x.val) = v (copy g (standard L r) x.val)) :
    u = v := by
  apply (standard L r).ext
  intro i
  obtain ⟨a,x,h,hx⟩ := clears E (standard B r i)
  have he := hl x
  rw [← hx,copy_smul,copy_standard,map_smul,map_smul] at he
  exact (h.map g).smul_left_cancel.mp he

end SharpPeriods.TensorConnection
