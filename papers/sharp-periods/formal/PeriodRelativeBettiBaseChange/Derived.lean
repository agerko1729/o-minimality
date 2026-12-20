module

public import PeriodRelativeBettiBaseChange.Arrow
public import PeriodRelativeBettiBaseChange.Cochains

@[expose] public section

/-!
# Pullback of the right derived image and its action on each cohomology sheaf
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry LongExact Schemes HomologicalComplex
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Node S) (u : T ⟶ S)

abbrev image : DerivedCategory.Plus (ShQ S) := Rational.image A.p A.i
abbrev pullDerived := Lift.through (pullQ u)

def model : image A ≅ Lift.send A.singular := Rational.scheme A.p A.i ≪≫ Lift.iso A.iso

theorem model_higher (n : ℕ) : Lift.atDegree (model A) n = A.groups n :=
  Lift.append (Rational.scheme A.p A.i) A.iso n

def derived : (pullDerived u).obj (image A) ⟶ image (A.change u) :=
  Lift.arrow (pullQ u) (model A) (model (A.change u)) (chain A u)

theorem derived_iso (h : Computes A u) : IsIso (derived A u) :=
  Lift.invertible _ _ _ _ (chain_quasi A u h)

def shift (n : ℕ) : (Lift.degree (ShQ T) n).obj ((pullDerived u).obj (image A)) ≅ (pullQ u).obj (pos A n).higher :=
  Lift.commute (pullQ u) (model A) n

private theorem paste {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B E : C} {P Q R U V : D} (j : A ≅ B) (k : B ≅ E) (i : P ⟶ Q) (w : Q ≅ R) (v : R ≅ U)
    (s : P ⟶ F.obj A) (t : V ≅ F.obj B) (g : V ⟶ R) (l : F.obj E ⟶ U)
    (h : i ≫ w.hom = s ≫ F.map j.hom ≫ t.inv ≫ g) (e : g ≫ v.hom = t.hom ≫ F.map k.hom ≫ l) :
    i = s ≫ F.map (j ≪≫ k).hom ≫ l ≫ (w ≪≫ v).inv := by
  apply (cancel_mono (w ≪≫ v).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [Iso.trans_hom,← Category.assoc,h,Category.assoc,Category.assoc,Category.assoc,e,Iso.inv_hom_id_assoc,
    Iso.trans_hom,F.map_comp,Category.assoc]

theorem cohomology (n : ℕ) :
    (Lift.degree (ShQ T) n).map (derived A u) = (shift A u n).hom ≫ higher (pos A n) u := by
  let B := A.change u
  have he := Lift.computes (pullQ u) (model A) (model B) (chain A u) n
  rw [model_higher,model_higher] at he
  have eq := paste (pullQ u) (A.groups n) (LocalSystem.neighborhood A.space n) _ (B.groups n)
    (LocalSystem.neighborhood B.space n) _ _ _ _ he (chain_computes A u n)
  have ma : A.groups n ≪≫ LocalSystem.neighborhood A.space n = (pos A n).model := Iso.trans_assoc _ _ _
  have mb : B.groups n ≪≫ LocalSystem.neighborhood B.space n = (pos B n).model := Iso.trans_assoc _ _ _
  rw [ma,mb] at eq
  exact eq

theorem proper [IsProper A.p.left] : IsIso (derived A u) := derived_iso A u (proper_computes A u)

theorem open_derived (h : Topology.IsOpenEmbedding (along u)) : IsIso (derived A u) :=
  derived_iso A u (opened_computes A u h)

theorem open_immersion [IsOpenImmersion u.left] : IsIso (derived A u) :=
  open_derived A u (along_embedding u)

end SharpPeriods.RelativeBetti.BaseChange
