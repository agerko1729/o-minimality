module

public import PeriodRelativeBettiExact.Preserves
public import PeriodRelativeBettiExact.Sequence

@[expose] public section

/-!
# The derived cohomology sequence of a row of complexes and its exact functoriality
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex

structure Trio (C : Type*) [Category C] [Abelian C] where
  obj : Tag → CochainComplex C ℕ
  f : obj .rel ⟶ obj .whole
  g : obj .whole ⟶ obj .part
  zero : f ≫ g = 0
  exact : (ShortComplex.mk _ _ zero).ShortExact

namespace Trio

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (A : Trio C) (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev short := ShortComplex.mk _ _ A.zero

abbrev term (j : Degree) := (A.obj j.tag).homology j.k

def arrow : ∀ j, A.term j ⟶ A.term j.next
  | ⟨.rel,k⟩ => homologyMap A.f k
  | ⟨.whole,k⟩ => homologyMap A.g k
  | ⟨.part,k⟩ => A.exact.δ k (k+1) rfl

def push : Trio D where
  obj j := (Snake.lifted F).obj (A.obj j)
  f := (Snake.lifted F).map A.f
  g := (Snake.lifted F).map A.g
  zero := (A.short.map (Snake.lifted F)).zero
  exact := Snake.exact F A.exact

abbrev via (j : Degree) : (A.push F).term j ≅ F.obj (A.term j) :=
  Snake.via F (A.obj j.tag) j.k

theorem preserves (j : Degree) : (A.via F j).inv ≫ (A.push F).arrow j = F.map (A.arrow j) ≫ (A.via F j.next).inv := by
  obtain ⟨t,k⟩ := j
  cases t with
  | rel => exact (ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ k).map A.f) F).symm
  | whole => exact (ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ k).map A.g) F).symm
  | part => exact Snake.preserves F A.exact k (k+1) rfl

theorem commutes (j : Degree) : (A.push F).arrow j ≫ (A.via F j.next).hom = (A.via F j).hom ≫ F.map (A.arrow j) := by
  rw [← Iso.inv_comp_eq,← Category.assoc,A.preserves,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Trio

def Row.trio (A : Row) (K : Type) [CommRing K] : Trio (ModuleCat K) where
  obj t := cochains K (A.space t)
  f := (cochainFunctor K).map A.first.op
  g := (cochainFunctor K).map A.second.op
  zero := (A.cochain K).zero
  exact := A.shortExact K

theorem Row.trio_arrow (A : Row) (K : Type) [CommRing K] (j : Degree) : (A.trio K).arrow j = A.arrow K j := by
  obtain ⟨t,k⟩ := j
  cases t <;> rfl

end SharpPeriods.RelativeBetti.LongExact
