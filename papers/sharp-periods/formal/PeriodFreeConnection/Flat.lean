module

public import PeriodFreeConnection.Operator

@[expose] public section

/-!
# Curvature of a pulled-back connection
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
  (f : A →ₐ[ℂ] B) {V : Type} [AddCommGroup V] [Module B V] (e : Module.Basis (Fin r) B V)
  (δ : Derivation ℂ B B)

variable (σ ρ : Derivation ℂ B B) (w : Fin r → A)

def mixed := ∑ i, ∑ j, (σ (f (D.x i))*δ (f (D.x j))) •
  copy f e (F.apply (D.component j) (F.apply (D.component i) w))

theorem symmetric : mixed D F f e δ σ w = mixed D F f e σ δ w := by
  unfold mixed
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,F.commutes (D.component j) (D.component i) (D.commute j i)]

theorem twice :
    act D F f e δ (contraction D F f e σ w) =
      (∑ i, δ (σ (f (D.x i))) • copy f e (F.apply (D.component i) w)) + mixed D F f e δ σ w := by
  unfold mixed
  simp only [contraction,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,rule,copied,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

def commutator :=
  (act D F f e δ).comp (act D F f e σ) - (act D F f e σ).comp (act D F f e δ)

theorem bracket (h : ∀ c, ρ c = δ (σ c) - σ (δ c)) :
    commutator D F f e δ σ = act D F f e ρ := by
  apply unique
  · intro b t
    simp only [commutator,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,rule,map_add,
      h,sub_smul,smul_sub]
    abel
  · intro i
    simp only [commutator,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,gen,twice]
    rw [symmetric D F f e δ σ]
    simp only [contraction,AddMonoidHom.coe_mk,ZeroHom.coe_mk,h,sub_smul,Finset.sum_sub_distrib]
    abel

def flat : FormalConnection.Flat B V where
  apply := operators D F f e
  leibniz := rule D F f e
  bracket t s q h a := (DFunLike.congr_fun (bracket D F f e t s q h) a).symm

theorem flat_copy :
    (flat D F f e).apply δ (copy f e w) = ∑ i, δ (f (D.x i)) • copy f e (F.apply (D.component i) w) :=
  copied D F f e δ w

end SharpPeriods.FreeConnection
