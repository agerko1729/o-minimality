module

public import PeriodRelativeBettiScalar.Cochains
public import PeriodRelativeBettiScalar.Class

@[expose] public section

/-!
# Coefficient change commutes with taking classes and Kronecker evaluation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory RelativeBetti.Kronecker Cycles.Transport

variable (K : Type) [Field K] [CharZero K] (P : TopPair.{0}) (k : ℕ)

abbrev short (K : Type) [CommRing K] (P : TopPair.{0}) (k : ℕ) := (chain K P).sc k

def liftCycle (x : Closed (short ℤ P k)) : Closed (short K P k) :=
  ⟨onChains K P k x.val,by
    change (chain K P).d k _ (onChains K P k x.1) = 0
    erw [← inc_d,show (chain ℤ P).d k _ x.val = 0 from x.2,map_zero]⟩

theorem inc_cls (x : Closed (short ℤ P k)) :
    inc K P k (cls _ x) = cls _ (liftCycle K P k x) := by
  let F := extend K
  let u := fun (A : ModuleCat.{0} ℤ) (a : A) => ((adj K).unit.app A a : F.obj A)
  have hu {A B : ModuleCat.{0} ℤ} (f : A ⟶ B) (a : A) : u B (f a) = F.map f (u A a) :=
    ConcreteCategory.congr_hom ((adj K).unit.naturality f) a
  let S := short ℤ P k
  let z : Closed (S.map F) := ⟨u _ x.val,by
    change F.map S.g (u _ x.val) = 0
    rw [← hu,show S.g x.val = 0 from x.2]
    exact map_zero (((adj K).unit.app S.X₃).hom)⟩
  let m : S.map F ⟶ short K P k :=
    (HomologicalComplex.shortComplexFunctor _ _ k).map (relative K (singularPair P)).hom
  change ShortComplex.homologyMap m ((S.mapHomologyIso F).inv (u _ (cls S x))) = _
  rw [map_cls F u hu S x z rfl,class_map]
  rfl

variable {K} {L : Type} [Field L] [CharZero L] (r : K →+ L)

def liftCocycle (x : Cocycles (short K P k)) : Cocycles (short L P k) :=
  ⟨onCo P k r x.val,by
    change (cochains L P).d k _ (onCo P k r x.val) = 0
    erw [← onCo_d,show (cochains K P).d k _ x.val = 0 from x.2,map_zero]
    rfl⟩

theorem post_cls (v : Cocycles (short K P k)) :
    post P k r (identify K P k (cls _ v)) = identify L P k (cls _ (liftCocycle P k r v)) := by
  refine ext L P k (unit L) fun x => ?_
  obtain ⟨z,rfl⟩ := onto (short ℤ P k) x
  erw [post_apply,inc_cls,inc_cls]
  change r (Kronecker.pair _ (cls _ v) (cls _ _)) = Kronecker.pair _ (cls _ _) (cls _ _)
  rw [Kronecker.eval,Kronecker.eval]
  exact (onCo_eval _ _ _ _ _).symm

end SharpPeriods.RelativeBetti.Scalar
