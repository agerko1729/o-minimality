module

public import PeriodTensorConnection.Directions
public import PeriodTensorConnection.Derivative
public import PeriodFreeConnection.Partial

@[expose] public section

/-!
# Horizontality of the field comparison over a principal open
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

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {n k : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin k))
  (S : Split A E.lattice) [Smooth (space A).hom] [SheafOfModules.IsLocallyFree S.sh]

variable {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)
  (g : B →ₐ[ℂ] L) (hf : ∀ a, g (algebraMap A B a) = Schemes.algebraMapOf p a)

include hf in
theorem compare :
    ∃ v : p.space S.sh ≃ₗ[L] (Fin r → L),
      (∀ x, v (S.point p x) = output E g x) ∧
      ∀ (δ : Derivation ℂ L L), Semiconj v (p.derivative (S.model C E.connection) δ)
        ((FreeConnection.flat D F g (standard L r)).apply δ) := by
  let e := S.fiber p
  obtain ⟨v,hv⟩ := equiv E g _ hf S e
  have a (x) : v (S.point p x) = output E g x := by rw [← S.fiber_map p]; exact hv x
  refine ⟨v,a,fun δ w => ?_⟩
  let G := S.model C E.connection
  let H := FreeConnection.flat D F g (standard L r)
  have b (x) : v (p.derivative G δ (e.map x)) = H.apply δ (v (e.map x)) := by
    simp only [e,S.fiber_map,G,S.derive,map_sum,map_smul,a,H,contract E C D,hf]
  change v (p.derivative G δ w) = H.apply δ (v w)
  rw [← e.expand w]
  have leib (a : L) (x : p.space S.sh) :
      p.derivative G δ (a • x) = δ a • x + a • p.derivative G δ x := p.leibniz G δ a x
  simp only [map_sum,leib,map_add,map_smul,b,H.leibniz]

end SharpPeriods.TensorConnection
