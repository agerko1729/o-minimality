module

public import PeriodRelativeBettiExact.NaturalDerived

@[expose] public section

/-!
# Contravariant functoriality on the distinguished triangles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape CategoryTheory.Pretriangulated
open AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

namespace Triple.Hom

variable {S : Schemes.Space} [LocallyOfFiniteType S.hom]
  {A B C : Triple S} (f : A.Hom B) (g : B.Hom C) (t : Tag)

theorem raw_id (A : Triple S) : (id A).raw t = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ?_)
  change (cochainFunctor ℚ).map (((id A).link t).tube U.unop).op = 𝟙 _
  rw [id_tube,op_id,CategoryTheory.Functor.map_id]

theorem raw_comp : (f.comp g).raw t = g.raw t ≫ f.raw t := by
  refine NatTrans.ext (funext fun U => ?_)
  change (cochainFunctor ℚ).map (((f.comp g).link t).tube U.unop).op = _
  rw [comp_tube,op_comp,Functor.map_comp]
  rfl

theorem rows_id (A : Triple S) : (id A).rows.app t = 𝟙 _ := by
  change transposed ((id A).raw t) = 𝟙 _
  rw [raw_id]
  rfl

theorem rows_comp : (f.comp g).rows.app t = g.rows.app t ≫ f.rows.app t := by
  change transposed ((f.comp g).raw t) = _
  rw [raw_comp]
  rfl

def resolve : CochainComplex (PshQ S) ℕ ⥤ DerivedCategory (ShQ S) :=
  Rational.sheafN (Image.space S) ⋙ embeddingUpNat.extendFunctor (ShQ S) ⋙ DerivedCategory.Q

private theorem identity' {U V : Type*} [Category U] [Category V] (F : U ⥤ V)
    {X : U} {P : V} (e : P ≅ F.obj X) (f : X ⟶ X) (h : f = 𝟙 _) :
    e.hom ≫ F.map f ≫ e.inv = 𝟙 _ := by rw [h,CategoryTheory.Functor.map_id,Category.id_comp,Iso.hom_inv_id]

private theorem composition' {U V : Type*} [Category U] [Category V] (F : U ⥤ V)
    {X Y Z : U} {P Q R : V} (e : P ≅ F.obj X) (a : Q ≅ F.obj Y) (b : R ≅ F.obj Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (v : X ⟶ Z) (h : v = f ≫ g) :
    e.hom ≫ F.map v ≫ b.inv = (e.hom ≫ F.map f ≫ a.inv) ≫ (a.hom ≫ F.map g ≫ b.inv) := by
  simp only [h,Functor.map_comp,Category.assoc,Iso.inv_hom_id_assoc]

theorem derived_id (A : Triple S) : (id A).derived t = 𝟙 _ :=
  identity' resolve (A.model.iso t) _ (rows_id t A)

theorem derived_comp : (f.comp g).derived t = g.derived t ≫ f.derived t :=
  composition' resolve (C.model.iso t) (B.model.iso t) (A.model.iso t) _ _ _ (f.rows_comp g t)

theorem triangle_id (A : Triple S) : (id A).triangle = 𝟙 _ := by
  apply Triangle.hom_ext
  · exact derived_id .rel A
  · exact derived_id .whole A
  · exact derived_id .part A

theorem triangle_comp : (f.comp g).triangle = g.triangle ≫ f.triangle := by
  apply Triangle.hom_ext
  · exact f.derived_comp g .rel
  · exact f.derived_comp g .whole
  · exact f.derived_comp g .part

end Triple.Hom

end SharpPeriods.RelativeBetti.LongExact
