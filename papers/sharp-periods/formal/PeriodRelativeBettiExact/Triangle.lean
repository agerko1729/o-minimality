module

public import PeriodRelativeBettiExact.Trio
public import PeriodRelativeBettiExact.Extend
public import PeriodRelativeBettiExact.Sign

@[expose] public section

/-!
# A distinguished triangle on the original objects from short exact resolutions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape CategoryTheory.Pretriangulated

namespace Trio

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C] (A : Trio C)

abbrev roll (t : Tag) := (A.obj t).extend embeddingUpNat
abbrev origin (t : Tag) := DerivedCategory.Q.obj (A.roll t)
abbrev triangle := DerivedCategory.triangleOfSES (Snake.plus A.exact)

structure Model where
  obj : Tag → DerivedCategory C
  iso : ∀ t, obj t ≅ A.origin t

namespace Model

variable {A} (P : A.Model)
local notation "H" => DerivedCategory.homologyFunctor C

def first : P.obj .rel ⟶ P.obj .whole := (P.iso .rel).hom ≫ A.triangle.mor₁ ≫ (P.iso .whole).inv
def second : P.obj .whole ⟶ P.obj .part := (P.iso .whole).hom ≫ A.triangle.mor₂ ≫ (P.iso .part).inv
def third : P.obj .part ⟶ (shiftFunctor _ (1:ℤ)).obj (P.obj .rel) :=
  (P.iso .part).hom ≫ A.triangle.mor₃ ≫ (shiftFunctor _ (1:ℤ)).map (P.iso .rel).inv

def triangle := Triangle.mk P.first P.second P.third

private theorem comm {X Y U V : DerivedCategory C} (a : X ≅ U) (b : Y ≅ V) (f : U ⟶ V) :
    (a.hom ≫ f ≫ b.inv) ≫ b.hom = a.hom ≫ f := by
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem a : P.first ≫ (P.iso .whole).hom = (P.iso .rel).hom ≫ A.triangle.mor₁ :=
  comm (P.iso .rel) (P.iso .whole) A.triangle.mor₁

theorem b : P.second ≫ (P.iso .part).hom = (P.iso .whole).hom ≫ A.triangle.mor₂ :=
  comm (P.iso .whole) (P.iso .part) A.triangle.mor₂

theorem c : P.third ≫ (shiftFunctor _ (1:ℤ)).map (P.iso .rel).hom = (P.iso .part).hom ≫ A.triangle.mor₃ :=
  comm (P.iso .part) ((shiftFunctor _ (1:ℤ)).mapIso (P.iso .rel)) A.triangle.mor₃

def certificate : P.triangle ≅ A.triangle :=
  Triangle.isoMk _ _ (P.iso .rel) (P.iso .whole) (P.iso .part) P.a P.b P.c

theorem distinguished : P.triangle ∈ distTriang _ :=
  isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished (Snake.plus A.exact)) _ P.certificate

abbrev term (j : Degree) := (H j.k).obj (P.obj j.tag)

def arrow : ∀ j, P.term j ⟶ P.term j.next
  | ⟨.rel,k⟩ => (H k).map P.first
  | ⟨.whole,k⟩ => (H k).map P.second
  | ⟨.part,k⟩ => DerivedCategory.HomologySequence.δ P.triangle k (k+1:ℕ) (by omega)

def bridge (j : Degree) : P.term j ≅ A.term j :=
  (H j.k).mapIso (P.iso j.tag) ≪≫ Snake.degrees (A.roll j.tag) j.k ≪≫ Snake.hv (A.obj j.tag) j.k

omit [Abelian C] [HasDerivedCategory C] in
theorem two_squares {U V X Y Z W : C} {f : U ⟶ V} {g : X ⟶ Y} {k : Z ⟶ W}
    {a : U ≅ X} {b : V ≅ Y} {c : X ≅ Z} {d : Y ≅ W}
    (h : f ≫ b.hom = a.hom ≫ g) (h' : g ≫ d.hom = c.hom ≫ k) :
    f ≫ (b ≪≫ d).hom = (a ≪≫ c).hom ≫ k := by
  simp only [Iso.trans_hom,Category.assoc,reassoc_of% h,h']

theorem compatible {s t : Tag} (f : P.obj s ⟶ P.obj t) (g : A.obj s ⟶ A.obj t)
    (h : f ≫ (P.iso t).hom = (P.iso s).hom ≫ DerivedCategory.Q.map (extendMap g embeddingUpNat)) (k : ℕ) :
    (H k).map f ≫ (P.bridge ⟨t,k⟩).hom = (P.bridge ⟨s,k⟩).hom ≫ homologyMap g k := by
  have he := (H k).congr_map h
  rw [Functor.map_comp,Functor.map_comp] at he
  exact two_squares he (two_squares ((DerivedCategory.homologyFunctorFactors C k).hom.naturality _)
    (extendHomologyIso_hom_naturality g embeddingUpNat rfl))

theorem boundary (k : ℕ) :
    P.arrow ⟨.part,k⟩ ≫ (P.bridge ⟨.rel,k+1⟩).hom = (P.bridge ⟨.part,k⟩).hom ≫ A.exact.δ k (k+1) rfl := by
  have ht : (k:ℤ) + 1 = (k+1:ℕ) := by omega
  have hd : (Snake.plus A.exact).δ k (k+1:ℕ) ht ≫ (Snake.hv (A.obj .rel) (k+1)).hom =
      (Snake.hv (A.obj .part) k).hom ≫ A.exact.δ k (k+1) rfl := by
    erw [← Iso.inv_comp_eq,← Category.assoc,Snake.via_plus A.exact k (k+1) rfl ht,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact two_squares ((H 0).homologySequenceδ_naturality P.certificate.hom k (k+1:ℕ) ht).symm
    (two_squares (Snake.triangle_sign (Snake.plus A.exact) k (k+1:ℕ) ht) hd)

theorem computes (j : Degree) : P.arrow j ≫ (P.bridge j.next).hom = (P.bridge j).hom ≫ A.arrow j := by
  obtain ⟨i,k⟩ := j
  cases i with
  | rel => exact P.compatible P.first A.f P.a k
  | whole => exact P.compatible P.second A.g P.b k
  | part => exact P.boundary k

end Model
end Trio

end SharpPeriods.RelativeBetti.LongExact
