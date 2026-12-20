module

public import PeriodRelativeBettiBaseChange.Scalar

@[expose] public section

/-!
# The base change comparison is natural for compatible cohomology operations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes TopologicalSpace Opposite
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

namespace OriginalLES
variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (u : T ⟶ S) {A : Node S} {B : Node T} (e : B = A.change u)

def reindex (U : Opens (Point S)) : B.space.tube (inverse u U) ⟶ A.space.tube U :=
  e.symm ▸ tube (pos A 0) u U

def onPre (j : ℕ) : pre (pos A j) ⟶ (Transfer.out (Image.map u)).obj (pre (pos B j)) :=
  e.symm ▸ classify (pos A j) u

theorem open_eq (j : ℕ) (U : Opens (Point S)) :
    (onPre u e j).app (op U) = (contra j).map (reindex u e U).op := by
  subst B
  rfl

def base (j : ℕ) : (pullQ u).obj (pos A j).higher ⟶ (pos B j).higher :=
  e.symm ▸ higher (pos A j) u

theorem base_eq (j : ℕ) : base u e j =
    (pullQ u).map (pos A j).model.hom ≫ Transfer.change (Image.map u) (onPre u e j) ≫ (pos B j).model.inv := by
  subst B
  rfl

theorem base_iso (j : ℕ) (h : Computes A u) : IsIso (base u e j) := by
  subst B
  exact higher_iso _ _ (h j)

private theorem compare {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b c d : C} {p q r s : D} (i : a ≅ b) (j : c ≅ d) (x : p ≅ q) (y : r ≅ s)
    (t : F.obj b ⟶ q) (w : F.obj d ⟶ s) (v : b ⟶ d) (l : q ⟶ s)
    (h : t ≫ l = F.map v ≫ w) :
    (F.map i.hom ≫ t ≫ x.inv) ≫ (x.hom ≫ l ≫ y.inv) =
      F.map (i.hom ≫ v ≫ j.inv) ≫ (F.map j.hom ≫ w ≫ y.inv) := by
  simp only [Category.assoc,F.map_comp,Iso.inv_hom_id_assoc]
  rw [← F.map_comp_assoc j.inv,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp,
    ← Category.assoc t,h,Category.assoc]

theorem commutes {A' : Node S} {B' : Node T} (e' : B' = A'.change u) {k l : ℕ}
    (v : Operation (pos A k) (pos A' l)) (w : Operation (pos B k) (pos B' l))
    (h : onPre u e k ≫ (Transfer.out (Image.map u)).map w.map = v.map ≫ onPre u e' l) :
    base u e k ≫ w.higher = (pullQ u).map v.higher ≫ base u e' l := by
  rw [base_eq,base_eq]
  exact compare (pullQ u) (pos A k).model (pos A' l).model (pos B k).model (pos B' l).model
    _ _ _ _ (Transfer.square (Image.map u) _ _ _ _ h)

end OriginalLES

end SharpPeriods.RelativeBetti.BaseChange
