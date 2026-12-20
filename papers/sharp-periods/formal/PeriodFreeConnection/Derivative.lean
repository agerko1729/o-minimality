module

public import PeriodFreeConnection.Fiber

@[expose] public section

/-!
# Flat derivative on a field-valued point of the affine base
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))

variable {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)

variable (δ : Derivation ℂ L L) [Smooth (space A).hom]

theorem derive (w : Fin r → A) :
    p.derivative (model D F) δ (copy (Schemes.algebraMapOf p) (fieldFrame p r) w) =
      contraction D F (Schemes.algebraMapOf p) (fieldFrame p r) δ w := by
  obtain ⟨C,h,_⟩ := AlgebraicBundle.shrink (sheaf A r) ⊤ p.center (allCenter p)
  let d := p.direction δ C h
  let g := Schemes.algebraMapOf p
  have e (a : A) : p.onRing C.U h (fromRing C.U a) = g a := DFunLike.congr_fun (baseField p C.U h) a
  rw [← push_lift p C.U h,p.computes (model D F) δ C.U h d,FieldPoint.Direction.contract]
  simp only [formula,map_sum,p.push_smul,push_lift,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul,← d.chain,e]

theorem operator_eq :
    p.derivative (model D F) δ = act D F (Schemes.algebraMapOf p) (fieldFrame p r) δ := by
  apply unique _ _ _ _ _ _ (p.leibniz (model D F) δ)
  intro i
  simpa only [copy_standard] using derive D F p δ (standard A r i)

def coefficient (g : A →ₐ[ℂ] L) (j k : Fin r) : L :=
  ∑ i, δ (g (D.x i)) * g (F.apply (D.component i) (standard A r j) k)

theorem field_matrix (j k : Fin r) :
    (fieldFrame p r).repr (p.derivative (model D F) δ (fieldFrame p r j)) k =
      coefficient D F δ (Schemes.algebraMapOf p) j k := by
  rw [operator_eq,gen]
  simp only [contraction,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,Finsupp.finsetSum_apply,
    map_smul,Finsupp.smul_apply,copy_repr,smul_eq_mul,coefficient]

end SharpPeriods.FreeConnection
