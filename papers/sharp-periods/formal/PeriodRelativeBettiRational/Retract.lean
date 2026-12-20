module

public import PeriodRelativeBettiRational.Category

@[expose] public section

/-!
# Isomorphisms and quasi-isomorphisms descend to retracts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

section

variable {C : Type*} [Category* C]
  {A B V W : C} (f : A ⟶ B) (g : V ⟶ W) (u : A ⟶ V) (v : V ⟶ A)
  (w : B ⟶ W) (z : W ⟶ B)

theorem of_retract (uv : u ≫ v = 𝟙 A) (wz : w ≫ z = 𝟙 B)
    (he : f ≫ w = u ≫ g) (hd : g ≫ z = v ≫ f) [IsIso g] : IsIso f := by
  refine ⟨⟨w ≫ inv g ≫ v,?_,?_⟩⟩
  · rw [← Category.assoc,he,Category.assoc,IsIso.hom_inv_id_assoc,uv]
  rw [Category.assoc,Category.assoc,← hd,IsIso.inv_hom_id_assoc,wz]

variable {D : Type*} [Category* D] {F G : C ⥤ D} (t : F ⟶ G)

theorem natural_retract (uv : u ≫ v = 𝟙 A) [IsIso (t.app V)] : IsIso (t.app A) :=
  of_retract _ (t.app V) (F.map u) (F.map v) (G.map u) (G.map v)
    (by rw [← F.map_comp,uv,F.map_id]) (by rw [← G.map_comp,uv,G.map_id])
    (t.naturality u).symm (t.naturality v).symm

end

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  {A B V W : HomologicalComplex C c} (f : A ⟶ B) (g : V ⟶ W) (u : A ⟶ V) (v : V ⟶ A)
  (w : B ⟶ W) (z : W ⟶ B)

theorem quasi_retract (uv : u ≫ v = 𝟙 A) (wz : w ≫ z = 𝟙 B)
    (he : f ≫ w = u ≫ g) (hd : g ≫ z = v ≫ f) (h : QuasiIso g) : QuasiIso f := by
  let _ := h
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_⟩
  let F := HomologicalComplex.homologyFunctor C c n
  have : IsIso (F.map g) := inferInstanceAs (IsIso (HomologicalComplex.homologyMap g n))
  exact of_retract (F.map f) (F.map g) (F.map u) (F.map v) (F.map w) (F.map z)
    (by rw [← F.map_comp,uv,F.map_id]) (by rw [← F.map_comp,wz,F.map_id])
    (by rw [← F.map_comp,← F.map_comp,he]) (by rw [← F.map_comp,← F.map_comp,hd])

end SharpPeriods.RelativeBetti.Rational
