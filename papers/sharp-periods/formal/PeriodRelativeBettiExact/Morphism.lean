module

public import PeriodRelativeBettiExact.Triangle

@[expose] public section

/-!
# Transporting a morphism of resolution sequences to the original triangles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape CategoryTheory.Pretriangulated

namespace Trio

variable {C : Type*} [Category C] [Abelian C] {A B : Trio C}

structure Map (A B : Trio C) where
  app : ∀ t, A.obj t ⟶ B.obj t
  first : app .rel ≫ B.f = A.f ≫ app .whole
  second : app .whole ≫ B.g = A.g ≫ app .part

namespace Map

variable (v : A.Map B)

def onShort : A.short ⟶ B.short :=
  { τ₁ := v.app .rel,τ₂ := v.app .whole,τ₃ := v.app .part,comm₁₂ := v.first,comm₂₃ := v.second }

abbrev groups (j : Degree) : A.term j ⟶ B.term j := homologyMap (v.app j.tag) j.k

variable {D : Type*} [Category D] [Abelian D] (F : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def push : (A.push F).Map (B.push F) where
  app t := (Snake.lifted F).map (v.app t)
  first := ((Snake.lifted F).mapShortComplex.map v.onShort).comm₁₂
  second := ((Snake.lifted F).mapShortComplex.map v.onShort).comm₂₃

theorem via (j : Degree) : (v.push F).groups j ≫ (B.via F j).hom = (A.via F j).hom ≫ F.map (v.groups j) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ j.k).map (v.app j.tag)) F

variable [HasDerivedCategory C] (P : A.Model) (R : B.Model)
local notation "H" => DerivedCategory.homologyFunctor C

def transfer : P.triangle ⟶ R.triangle :=
  P.certificate.hom ≫ DerivedCategory.triangleOfSES.map (Snake.plus A.exact) (Snake.plus B.exact)
    ((embeddingUpNat.extendFunctor C).mapShortComplex.map v.onShort) ≫ R.certificate.inv

def derived (t : Tag) : P.obj t ⟶ R.obj t :=
  (P.iso t).hom ≫ DerivedCategory.Q.map (extendMap (v.app t) embeddingUpNat) ≫ (R.iso t).inv

theorem components : (v.transfer P R).hom₁ = v.derived P R .rel ∧ (v.transfer P R).hom₂ = v.derived P R .whole ∧
    (v.transfer P R).hom₃ = v.derived P R .part := ⟨rfl,rfl,rfl⟩

theorem cohomology (j : Degree) :
    (H j.k).map (v.derived P R j.tag) ≫ (R.bridge j).hom = (P.bridge j).hom ≫ v.groups j := by
  let g := v.app j.tag
  have he : (v.derived P R j.tag) ≫ (R.iso j.tag).hom = (P.iso j.tag).hom ≫
      DerivedCategory.Q.map (extendMap g embeddingUpNat) := by
    erw [derived,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hu := (H j.k).congr_map he
  rw [Functor.map_comp,Functor.map_comp] at hu
  exact Model.two_squares hu (Model.two_squares ((DerivedCategory.homologyFunctorFactors C j.k).hom.naturality _)
    (extendHomologyIso_hom_naturality g embeddingUpNat rfl))

end Map
end Trio

end SharpPeriods.RelativeBetti.LongExact
