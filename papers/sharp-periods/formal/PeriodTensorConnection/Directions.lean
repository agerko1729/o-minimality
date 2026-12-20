module

public import PeriodTensorConnection.Equivalent

@[expose] public section

/-!
# Comparing derivative operators in independent coframes across an étale map
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} {F : FormalConnection.Flat B (Fin r → B)} {q : A}
  (E : ApparentLattice.Extension F q)

variable {n k : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin k))

theorem prolonged (d : Derivation ℂ B B) :
    d = ∑ i, d (algebraMap A B (C.x i)) • ApparentLattice.prolong A B (C.component i) := by
  apply AlgebraicBundle.Fields.determined (K := A)
  intro x
  have he := FreeConnection.chain C (IsScalarTower.toAlgHom ℂ A B) d x
  let v : Derivation ℂ B B →+ B := {
    toFun a := a (algebraMap A B x)
    map_zero' := rfl
    map_add' _ _ := rfl }
  change _ = v _
  rw [map_sum]
  simp only [v,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Derivation.smul_apply,smul_eq_mul,ApparentLattice.prolong_eq]
  exact he

theorem lattice_derivative (d : Derivation ℂ B B) (w : E.lattice) :
    F.apply d w.val =
      ∑ i, d (algebraMap A B (C.x i)) • (E.connection.apply (C.component i) w).val := by
  conv_lhs => rw [prolonged C d]
  simp only [map_sum,map_smul,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,E.horizontal]

variable {L : Type} [CommRing L] [Algebra ℂ L] (g : B →ₐ[ℂ] L)
  {V : Type} [AddCommGroup V] [Module L V]
  (t : (Fin r → B) →+ V) (ht : ∀ b w, t (b • w) = g b • t w)

include ht in
theorem weighted (c : Fin k → L) (w : E.lattice) :
    ∑ j, c j • t (F.apply (D.component j) w.val) =
      ∑ i, (∑ j, c j * g (D.component j (algebraMap A B (C.x i)))) •
        t (E.connection.apply (C.component i) w).val := by
  simp only [lattice_derivative E C,map_sum,ht,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem contract (δ : Derivation ℂ L L) (w : E.lattice) :
    (FreeConnection.flat D F g (standard L r)).apply δ (output E g w) =
      ∑ i, δ (g (algebraMap A B (C.x i))) • output E g (E.connection.apply (C.component i) w) := by
  change (FreeConnection.flat D F g _).apply δ (copy g _ w.val) = _
  rw [flat_copy,weighted E C D g _ (copy_smul g _)]
  simp only [← chain D g δ]
  rfl

end SharpPeriods.TensorConnection
