module

public import PeriodRelativeBettiExact.Sequence

@[expose] public section

/-!
# Rows from topological embeddings with empty markings on their two absolute terms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

def ofRight {P Q : TopPair.{0}} [IsEmpty P.left] (f : P.right ⟶ Q.right) : P ⟶ Q :=
  TopPair.ofHom f (TopCat.ofHom (⟨isEmptyElim,continuous_of_discreteTopology⟩ : C(P.left,Q.left)))
    (by ext x; exact isEmptyElim (show P.left from x))

def Row.build (A : Tag → TopPair.{0}) (e : (A .whole).right ≅ (A .rel).right)
    (d : (A .part).right ≅ (A .rel).left) (h : IsEmpty (A .whole).left) (h' : IsEmpty (A .part).left) : Row where
  space := A
  emptyWhole := h
  emptyPart := h'
  first := ofRight e.hom
  second := ofRight (d.hom ≫ (A .rel).hom ≫ e.inv)
  iso := inferInstanceAs (IsIso e.hom)
  marked := d
  square := by change (d.hom ≫ (A .rel).hom ≫ e.inv) ≫ e.hom = _; simp

def Row.Map.ofPoints {A B : Row} (f : ∀ i, A.space i ⟶ B.space i)
    (ha : ∀ x, (f .rel).hom.right (A.first.hom.right x) = B.first.hom.right ((f .whole).hom.right x))
    (hb : ∀ x, (f .whole).hom.right (A.second.hom.right x) = B.second.hom.right ((f .part).hom.right x)) :
    A.Map B where
  a := f
  fst := Cycles.Transport.pair_ext (ConcreteCategory.hom_ext _ _ ha)
  snd := Cycles.Transport.pair_ext (ConcreteCategory.hom_ext _ _ hb)

end SharpPeriods.RelativeBetti.LongExact
