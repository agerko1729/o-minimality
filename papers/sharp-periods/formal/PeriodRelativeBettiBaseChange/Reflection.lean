module

public import PeriodRelativeBettiBaseChange.ComplexHigher
public import PeriodRelativeBettiBaseChange.Counterexample
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The complex coefficient functor detects rational isomorphisms on every analytic space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes TopologicalSpace
attribute [local instance] HasDerivedCategory.standard
namespace Reflection
open Rational

private def pairWith {V : ModQ} (f : Module.Dual ℚ V) (W : ModQ) (w : W) : V ⟶ W :=
  ModuleCat.ofHom (f.smulRight w)

theorem includes (V : ModQ) : Mono (scalarAdj.unit.app V) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro f
  rw [map_sub,sub_eq_zero]
  let W := res.obj (ModuleCat.of ℂ ℂ)
  let a : V ⟶ res.obj (ModuleCat.of ℂ ℂ) := pairWith f W (1 : ℂ)
  have eq := congrArg (mate a) h
  change mate a (Rational.u V x) = mate a (Rational.u V y) at eq
  erw [mate_apply,mate_apply] at eq
  change (algebraMap ℚ ℂ) (f x) * 1 = (algebraMap ℚ ℂ) (f y) * 1 at eq
  rw [mul_one,mul_one] at eq
  exact (algebraMap ℚ ℂ).injective eq

variable (X : TopCat.{0})

def insertQ (P : Psh X) : P ⟶ (preRes X).obj ((preExc X).obj P) where
  app V := scalarAdj.unit.app (P.obj V)
  naturality _ _ f := scalarAdj.unit.naturality (P.map f)

theorem mono (P : Psh X) : Mono (insertQ X P) := by
  have (V : (Opens X)ᵒᵖ) : Mono ((insertQ X P).app V) := includes _
  exact NatTrans.mono_of_mono_app _

def extend (F : Sh X) : F ⟶ (forget X).obj ((complexify X).obj F) :=
  (asIso (sheafificationAdjunction (J X) ModQ).counit).inv.app F ≫ (Rational.sheaf X).map (insertQ X F.presheaf) ≫
    (Rational.commute X).hom.app ((preExc X).obj F.presheaf)

theorem belongs (F : Sh X) : Mono (extend X F) := by
  have := mono X F.presheaf
  have := (Rational.sheaf X).map_mono (insertQ X F.presheaf)
  let v := (asIso (sheafificationAdjunction (J X) ModQ).counit).app F
  let w := (Rational.commute X).app ((preExc X).obj F.presheaf)
  exact mono_comp v.inv ((Rational.sheaf X).map (insertQ X F.presheaf) ≫ w.hom)

theorem square {F G : Sh X} (f : F ⟶ G) :
    f ≫ extend X G = extend X F ≫ (forget X).map ((complexify X).map f) := by
  have eq : f.hom ≫ insertQ X G.presheaf = insertQ X F.presheaf ≫ (preRes X).map ((preExc X).map f.hom) :=
    NatTrans.ext (funext fun V => scalarAdj.unit.naturality (f.hom.app V))
  let e := (asIso (sheafificationAdjunction (J X) ModQ).counit).inv
  have hv : f ≫ e.app G = e.app F ≫ (Rational.sheaf X).map f.hom := e.naturality f
  have hw := (Rational.commute X).hom.naturality ((preExc X).map f.hom)
  unfold extend
  erw [← Category.assoc,hv,Category.assoc,← Functor.map_comp_assoc,eq,Functor.map_comp_assoc,hw]
  erw [Category.assoc,Category.assoc]
  rfl

theorem faithful : (complexify X).Faithful where
  map_injective {F G} f g h := by
    let _ := belongs X G
    apply (cancel_mono (extend X G)).mp
    erw [square,square,h]

theorem conservative : (complexify X).ReflectsIsomorphisms := by
  let _ := faithful X
  infer_instance

end Reflection

end SharpPeriods.RelativeBetti.BaseChange
