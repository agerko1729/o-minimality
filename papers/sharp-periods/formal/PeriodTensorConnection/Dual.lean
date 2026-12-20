module

public import PeriodTensorConnection.Fiber

@[expose] public section

/-!
# Complex covectors as the dual of the field-valued fiber
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection


open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

section duality
variable (R W : Type) [CommRing R] [AddCommGroup W] [Module R W] [Algebra R ℂ]

def unbase (v : Module.Dual ℂ (ℂ ⊗[R] W)) : (W →ₛₗ[algebraMap R ℂ] ℂ) where
  toFun a := v (inc R ℂ W a)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' a x := by
    rw [inc_smul,map_smul]

def restrictDual : Module.Dual ℂ (ℂ ⊗[R] W) →ₗ[ℂ] (W →ₛₗ[algebraMap R ℂ] ℂ) where
  toFun := unbase R W
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem bijective : Bijective (restrictDual R W) := by
  constructor
  · intro v w h
    have l (x : W) : v (inc R ℂ _ x) = w (inc R ℂ _ x) :=
      DFunLike.congr_fun h x
    apply LinearMap.ext
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul b x => rw [coeff,map_smul,map_smul,l]
    | add _ _ a b => rw [map_add,map_add,a,b]
  · intro v
    let u : W →ₗ[R] ℂ := {
      toFun := v
      map_add' := v.map_add
      map_smul' a x := by rw [v.map_smulₛₗ,RingHom.id_apply,IsScalarTower.algebraMap_smul] }
    refine ⟨u.liftBaseChange ℂ,LinearMap.ext fun x => ?_⟩
    change u.liftBaseChange ℂ (1 ⊗ₜ[R] x) = _
    rw [LinearMap.liftBaseChange_tmul,one_smul]
    rfl

end duality

variable {X : Schemes.Space} (M : X.left.Modules) (p : FieldPoint X ℂ)

def dualFiber : Module.Dual ℂ (p.space M) ≃ₗ[ℂ] Dual M p :=
  LinearEquiv.ofBijective (restrictDual p.ring (Stalk.space M p.center))
    (bijective p.ring (Stalk.space M p.center))

theorem dual_eval (v : Module.Dual ℂ (p.space M)) (U : Op X) (h : p.center ∈ U.val)
    (w : Op.sections U M) :
    (dualFiber M p v).eval w = v (p.push M U h w) := Dual.eq_germ _ _ h

end SharpPeriods.TensorConnection
