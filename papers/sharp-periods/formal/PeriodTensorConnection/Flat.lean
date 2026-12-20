module

public import PeriodTensorConnection.Operator

@[expose] public section

/-!
# Extension of scalars preserves zero curvature
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

variable {A B M : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [AddCommGroup M] [Module A M]
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)
  (δ : Derivation ℂ B B)

variable (σ ρ : Derivation ℂ B B) (w : M)

def mixed := ∑ i, ∑ j, (σ (algebraMap A B (D.x i))*δ (algebraMap A B (D.x j))) •
  inc A B M (F.apply (D.component j) (F.apply (D.component i) w))

omit [IsScalarTower ℂ A B] in
theorem symmetric : mixed D F δ σ w = mixed D F σ δ w := by
  unfold mixed
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,F.commutes (D.component j) (D.component i) (D.commute j i)]

theorem twice :
    act D F δ (trans D F σ w) =
      (∑ i, δ (σ (algebraMap A B (D.x i))) • inc A B M (F.apply (D.component i) w)) + mixed D F δ σ w := by
  unfold mixed
  simp only [trans,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,rule,gen,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

def commutator :=
  (act D F δ).comp (act D F σ) - (act D F σ).comp (act D F δ)

theorem bracket (h : ∀ c, ρ c = δ (σ c) - σ (δ c)) :
    commutator D F δ σ = act D F ρ := by
  have l (b c : B) (t : B ⊗[A] M) : (b-c) • t = b • t - c • t := sub_smul b c t
  apply unique
  · intro b t
    simp only [commutator,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,rule,map_add,
      h,l,smul_sub]
    abel
  · intro i
    simp only [commutator,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,gen,twice]
    rw [symmetric D F δ σ]
    simp only [trans,AddMonoidHom.coe_mk,ZeroHom.coe_mk,h,l,Finset.sum_sub_distrib]
    abel

def flat : FormalConnection.Flat B (B ⊗[A] M) where
  apply := operators D F
  leibniz := rule D F
  bracket t s q h a := (DFunLike.congr_fun (bracket D F t s q h) a).symm

theorem formula :
    (flat D F).apply δ (inc A B M w) = ∑ i, δ (algebraMap A B (D.x i)) • inc A B M (F.apply (D.component i) w) :=
  gen D F δ w

end SharpPeriods.TensorConnection
