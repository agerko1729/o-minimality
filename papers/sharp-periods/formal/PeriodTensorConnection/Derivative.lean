module

public import PeriodTensorConnection.Fiber

@[expose] public section

/-!
# Differentiating the images of the global generators at field points
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle FreeConnection
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : ℕ}
variable {M : Type} [AddCommGroup M] [Module A M] (S : Split A M)
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)
variable {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)
namespace Split

variable (δ : Derivation ℂ L L) [Smooth (space A).hom] [SheafOfModules.IsLocallyFree S.sh]

theorem derive (w : M) :
    p.derivative (S.model D F) δ (S.point p w) =
      ∑ i, δ (Schemes.algebraMapOf p (D.x i)) • S.point p (F.apply (D.component i) w) := by
  obtain ⟨C,h,_⟩ := AlgebraicBundle.shrink S.sh ⊤ p.center (allCenter p)
  let d := p.direction δ C h
  have e (a : A) : p.onRing C.U h (fromRing C.U a) = Schemes.algebraMapOf p a :=
    DFunLike.congr_fun (baseField p C.U h) a
  rw [← push_eq S p C.U h,p.computes (S.model D F) δ C.U h d,FieldPoint.Direction.contract]
  simp only [model,formula,map_sum,p.push_smul,push_eq,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul,← d.chain,e]

end Split

end SharpPeriods.TensorConnection
