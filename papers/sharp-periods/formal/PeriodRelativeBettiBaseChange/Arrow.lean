module

public import PeriodRelativeBettiBaseChange.Lift

@[expose] public section

/-!
# A morphism in the bounded below derived category from a cochain comparison
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open LongExact.Snake
namespace Lift
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

theorem map_iso {K L : CochainComplex C ℕ} (a : K ⟶ L) (ha : QuasiIso a) : IsIso (map a) := by
  apply Localization.inverts (DerivedCategory.Plus.Q (C := C)) (CochainComplex.Plus.quasiIso C) _
  apply (CochainComplex.Plus.quasiIso_iff _ _).mpr
  exact (quasiIso_extendMap_iff a embeddingUpNat).mpr ha

def iso {K L : CochainComplex C ℕ} (e : K ≅ L) : send K ≅ send L :=
  (DerivedCategory.Plus.Q (C := C)).mapIso (ObjectProperty.isoMk _ ((embeddingUpNat.extendFunctor _).mapIso e))

variable {A : DerivedCategory.Plus C} {B : DerivedCategory.Plus D}
  {K : CochainComplex C ℕ} {L : CochainComplex D ℕ}

def atDegree (e : A ≅ send K) (n : ℕ) := (degree C n).mapIso e ≪≫ units K n

theorem append {M : CochainComplex C ℕ} (e : A ≅ send K) (t : K ≅ M) (n : ℕ) :
    atDegree (e ≪≫ iso t) n = atDegree e n ≪≫ (homologyFunctor C _ n).mapIso t := by
  apply Iso.ext
  change (degree C n).map (e.hom ≫ map t.hom) ≫ (units M n).hom =
    ((degree C n).map e.hom ≫ (units K n).hom) ≫ homologyMap t.hom n
  rw [Functor.map_comp,Category.assoc,natural,Category.assoc]

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (e : A ≅ send K) (t : B ≅ send L) (h : (lifted F).obj K ⟶ L)

def first := (through F).mapIso e ≪≫ positive F K

def arrow : (through F).obj A ⟶ B := (first F e).hom ≫ map h ≫ t.inv

theorem invertible (hh : QuasiIso h) : IsIso (arrow F e t h) := by
  unfold arrow
  have := map_iso h hh
  infer_instance

def commute (n : ℕ) :
    (degree D n).obj ((through F).obj A) ≅ F.obj ((degree C n).obj A) :=
  atDegree (first F e) n ≪≫ via F K n ≪≫ F.mapIso (atDegree e n).symm

theorem computes (n : ℕ) :
    (degree D n).map (arrow F e t h) ≫ (atDegree t n).hom =
      (commute F e n).hom ≫ F.map (atDegree e n).hom ≫ (via F K n).inv ≫ homologyMap h n := by
  let J := degree D n
  have ha : J.map (arrow F e t h) ≫ J.map t.hom = J.map (first F e).hom ≫ J.map (map h) := by
    rw [← J.map_comp,arrow,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,J.map_comp]
  have hb : J.map (arrow F e t h) ≫ (atDegree t n).hom = (atDegree (first F e) n).hom ≫ homologyMap h n :=
    LongExact.Trio.Model.two_squares ha (natural h n)
  let r := F.mapIso (atDegree e n)
  change _ = ((atDegree (first F e) n).hom ≫ (via F K n).hom ≫ r.inv) ≫ r.hom ≫ _
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id_assoc]
  exact hb

end Lift

end SharpPeriods.RelativeBetti.BaseChange
