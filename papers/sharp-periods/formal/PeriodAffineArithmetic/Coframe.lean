module

public import PeriodArithmeticOpen.Theorem
public import PeriodFreeConnection.Arithmetic

@[expose] public section

/-!
# The free differential module in chosen algebraic coordinates
-/

namespace SharpPeriods.AffineArithmetic

open Set Function Filter AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Passage between differential coordinates and coframes
-/

section fCoords

open scoped Classical
variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
    {x : Fin n → A} {d : Fin n → Derivation ℂ A A}

theorem zero (h : Variation.Coordinates x d) {T : Type} [CommRing T] {g : A →+* T}
    (U : Spread.Cross g) (hb : ∀ a, U.op (algebraMap ℂ A a) = 0) (hx : ∀ i, U.op (x i) = 0) :
    ∀ a, U.op a = 0 := by
  let _ : Algebra A T := g.toAlgebra
  let _ : Algebra ℂ T := (g.comp (algebraMap ℂ A)).toAlgebra
  have : IsScalarTower ℂ A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D : Derivation ℂ A T := Derivation.mk' {
    toFun := U.op
    map_add' := U.op.map_add
    map_smul' a v := by
      simp only [Algebra.smul_def,U.product,hb,zero_mul,zero_add,RingHom.id_apply]
      rfl } (by
    intro a b
    change U.op (a*b) = g a * U.op b + g b * U.op a
    rw [U.product];ring)
  have he : D = 0 := h.separates hx
  exact fun a => congrArg (fun u : Derivation ℂ A T => u a) he

def coframe (h : Variation.Coordinates x d) : Coframe.Coordinates ℂ A (Fin n) where
  x := x
  frame i := IntegralModels.operator (d i)
  base i := (d i).map_algebraMap
  dual := h.dual
  commute := h.commute
  unique U V a b u := sub_eq_zero.mp (zero h (U.diff V) (fun c => sub_eq_zero.mpr (a c))
    (fun i => sub_eq_zero.mpr (b i)) u)

theorem component (h : Variation.Coordinates x d) : (coframe h).component = d :=
  funext fun _ => Derivation.ext (fun _ => rfl)

theorem coordinates (D : Coframe.Coordinates ℂ A (Fin n)) : Variation.Coordinates D.x D.component := by
  refine ⟨D.dual,top_unique (fun w _ => ?_)⟩
  rw [← D.linear_repr w]
  change (∑ i, D.repr w i • KaehlerDifferential.D ℂ A (D.x i)) ∈ _
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨i,rfl⟩

end fCoords

/-!
## The free differential module in chosen algebraic coordinates
-/

section fFreeBasis

open scoped Classical
variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
    {x : Fin n → A} {d : Fin n → Derivation ℂ A A}
variable (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))

def matrix : Fin n → Matrix (Fin r) (Fin r) A :=
  fun i j k => F.apply (D.component i) (FreeConnection.standard A r j) k

variable {M : Type} [AddCommGroup M] [Module A M] (G : FormalConnection.Flat A M)
    (v : Module.Basis (Fin r) A M)

def change : Derivation ℂ A A →ₗ[A] ((Fin r → A) →+ (Fin r → A)) where
  toFun δ := v.equivFun.toLinearMap.toAddMonoidHom.comp ((G.apply δ).comp v.equivFun.symm.toLinearMap.toAddMonoidHom)
  map_add' δ ε := by
    apply AddMonoidHom.ext
    intro w
    change v.equivFun (G.apply (δ+ε) _) = _
    rw [map_add,AddMonoidHom.add_apply,map_add]
    rfl
  map_smul' a δ := by
    apply AddMonoidHom.ext
    intro w
    change v.equivFun (G.apply (a • δ) _) = _
    rw [map_smul,AddMonoidHom.smul_apply,map_smul]
    rfl

theorem change_apply (δ : Derivation ℂ A A) (w) :
    change G v δ w = v.equivFun (G.apply δ (v.equivFun.symm w)) := rfl

def free : FormalConnection.Flat A (Fin r → A) where
  apply := change G v
  leibniz δ a w := by
    rw [change_apply,map_smul,G.leibniz,map_add,map_smul,map_smul,v.equivFun.apply_symm_apply,change_apply]
  bracket δ ε η h w := by
    simp only [change_apply,LinearEquiv.symm_apply_apply,← map_sub,G.bracket δ ε η h]

theorem free_matrix (h : Variation.Coordinates x d) :
    matrix (coframe h) (free G v) = Variation.matrix G d v := by
  funext i j k
  change change G v ((coframe h).component i) (FreeConnection.standard A r j) k = _
  have he : v.equivFun.symm (FreeConnection.standard A r j) = v j := by
    rw [Pi.basisFun_apply]; simp
  rw [change_apply,component,he]
  rfl

end fFreeBasis

end
end SharpPeriods.AffineArithmetic
