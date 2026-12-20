module

public import PeriodRelativeBettiScalar.Homology

@[expose] public section

/-!
# Postcomposition of functionals along an extension of scalars
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory Module

namespace Extension
variable {K : Type} [Field K] {A : ModuleCat.{0} ℤ} {B : ModuleCat.{0} K}
  (j : (extend K).obj A ≅ B)

def insert : A →+ B :=
  ((adj K).unit.app A ≫ (restrict K).map j.hom).hom.toAddMonoidHom

def equiv : (B ⟶ unit K) ≃ (A ⟶ (restrict K).obj (unit K)) :=
  (j.homCongr (Iso.refl _)).symm.trans ((adj K).homEquiv _ _)

theorem equiv_apply (v : B ⟶ unit K) (x : A) : equiv j v x = v (insert j x) := by
  change (adj K).homEquiv _ _ (j.hom ≫ v ≫ 𝟙 _) x = _
  rw [Category.comp_id,Adjunction.homEquiv_unit,Functor.map_comp]
  rfl

theorem ext {u v : Dual K B} (h : ∀ x, u (insert j x) = v (insert j x)) : u = v := by
  have he : ModuleCat.ofHom u = ModuleCat.ofHom v := by
    apply (equiv j).injective
    ext x
    rw [equiv_apply,equiv_apply]
    exact h x
  exact congrArg ModuleCat.Hom.hom he

def lift (v : A →+ K) : Dual K B :=
  ((equiv j).symm (linearize (W := (restrict K).obj (unit K)) v)).hom

theorem lift_apply (v : A →+ K) (x : A) : lift j v (insert j x) = v x := by
  let g := linearize (W := (restrict K).obj (unit K)) v
  change (equiv j).symm g (insert j x) = g x
  rw [← equiv_apply,Equiv.apply_symm_apply]

theorem natural {A' : ModuleCat.{0} ℤ} {B' : ModuleCat.{0} K}
    (j' : (extend K).obj A' ≅ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : (extend K).map f ≫ j'.hom = j.hom ≫ g) (x : A) :
    insert j' (f x) = g (insert j x) := by
  have he : f ≫ (adj K).unit.app A' ≫ (restrict K).map j'.hom =
      (adj K).unit.app A ≫ (restrict K).map j.hom ≫ (restrict K).map g := by
    rw [← Category.assoc,← Functor.id_map f,(adj K).unit.naturality,Category.assoc]
    change _ ≫ (restrict K).map ((extend K).map f) ≫ _ = _
    rw [← Functor.map_comp,h,Functor.map_comp]
  exact ConcreteCategory.congr_hom he x

variable {L : Type} [Field L] {C : ModuleCat.{0} L} (l : (extend L).obj A ≅ C) (r : K →+ L)

def map : Dual K B →+ Dual L C where
  toFun u := lift l (r.comp (u.toAddMonoidHom.comp (insert j)))
  map_add' u v := ext l fun x => by
    simp only [lift_apply,LinearMap.add_apply,AddMonoidHom.comp_apply]
    exact map_add r _ _
  map_zero' := ext l fun x => by
    rw [lift_apply]
    exact map_zero r

theorem value (u : Dual K B) (x : A) :
    map j l r u (insert l x) = r (u (insert j x)) := lift_apply _ _ _

theorem left (s : L →+ K) (hs : Function.LeftInverse s r) : Function.LeftInverse (map l j s) (map j l r) :=
  fun u => ext j fun x => by rw [value,value];exact hs _

end Extension

end SharpPeriods.RelativeBetti.Scalar
