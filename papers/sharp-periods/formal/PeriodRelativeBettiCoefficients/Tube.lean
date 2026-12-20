module

public import PeriodRelativeBettiCoefficients.Functors

@[expose] public section

/-!
# Naturality under isomorphisms of singular cochain models
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Rational (sh mapIso)

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (C : A ⥤ B) [C.Additive] [PreservesFiniteLimits C] [PreservesFiniteColimits C]

theorem cube {Q Q' : CochainComplex A ℕ} {P P' : CochainComplex B ℕ}
    (u : Q ⟶ Q') (v : P ⟶ P') (a : (onNat C).obj Q ⟶ P) (b : (onNat C).obj Q' ⟶ P')
    (h : (onNat C).map u ≫ b = a ≫ v) (k : ℕ) :
    C.map (homologyMap u k) ≫ (mapIso C Q' k).inv ≫ homologyMap b k =
    ((mapIso C Q k).inv ≫ homologyMap a k) ≫ homologyMap v k := by
  rw [reassoc_of% (commute_inv C u k),← homologyMap_comp,h,homologyMap_comp,Category.assoc]

variable {Q R S : A} {D D' D'' Z : B}

omit [Abelian A] [Abelian B] [C.Additive] [PreservesFiniteLimits C] [PreservesFiniteColimits C] in
theorem before (q : Q ≅ R) (r : S ≅ R) (u : D ≅ D') (v : D' ≅ D'') (w : D ≅ D'')
    (a : C.obj R ⟶ Z) (b : Z ⟶ D'') (c : C.obj S ⟶ D')
    (h : u.hom ≫ v.hom = w.hom) (he : C.map r.hom ≫ a ≫ b = c ≫ v.hom) :
    (C.map q.hom ≫ a ≫ b ≫ w.inv) ≫ u.hom = C.map (q.hom ≫ r.inv) ≫ c := by
  apply (cancel_mono v.hom).mp
  simp only [Category.assoc,h,Iso.inv_hom_id,Category.comp_id,Functor.map_comp,← he]
  rw [← C.map_comp_assoc r.inv r.hom,Iso.inv_hom_id,C.map_id,Category.id_comp]

omit [Abelian A] [Abelian B] [C.Additive] [PreservesFiniteLimits C] [PreservesFiniteColimits C] in
theorem combine {L : A} {Y : B} (q : Q ⟶ R) (r : R ⟶ S) (s : S ⟶ L)
    (a : C.obj Q ⟶ D) (b : C.obj R ⟶ D') (c : C.obj S ⟶ Z) (f : C.obj L ⟶ Y)
    (d : D ⟶ D') (d' : D' ⟶ D'') (z : Z ⟶ D'') (y : D'' ⟶ Y)
    (h : a ≫ d = C.map q ≫ b) (h' : b ≫ d' = C.map r ≫ c ≫ z)
    (h'' : c ≫ z ≫ y = C.map s ≫ f) :
    a ≫ d ≫ d' ≫ y = C.map (q ≫ r ≫ s) ≫ f := by
  rw [reassoc_of% h,reassoc_of% h',h'']
  simp only [Functor.map_comp, Category.assoc]

omit [Abelian A] [Abelian B] [C.Additive] [PreservesFiniteLimits C] [PreservesFiniteColimits C] in
theorem mate {F : B ⥤ A} (adj : C ⊣ F)
    (a : C.obj Q ⟶ D) (b : R ⟶ F.obj D') (u : Q ⟶ R) (v : D ⟶ D')
    (h : a ≫ v = C.map u ≫ (adj.homEquiv _ _).symm b) :
    adj.homEquiv _ _ a ≫ F.map v = u ≫ b := by
  rw [← Adjunction.homEquiv_naturality_right,h,Adjunction.homEquiv_naturality_left,
    Equiv.apply_symm_apply]

end SharpPeriods.RelativeBetti.Coefficients
