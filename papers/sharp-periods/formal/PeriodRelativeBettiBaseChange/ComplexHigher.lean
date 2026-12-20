module

public import PeriodRelativeBettiBaseChange.Scalar
public import PeriodRelativeBettiCoefficients.Derived

@[expose] public section

/-!
# The comparison of the complex cones and its induced higher direct image maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Node S) (u : T ⟶ S) (k : ℕ)

private theorem route {C D X Y : Type*} [Category* C] [Category* D] [Category* X] [Category* Y]
    (F : C ⥤ D) (H : D ⥤ Y) (J : C ⥤ X) (E : X ⥤ Y) (t : F ⋙ H ≅ J ⋙ E)
    {a b : C} {v w : D} {r : X} {q p : Y}
    (s : v ≅ F.obj a) (l : F.obj b ≅ w) (g : E.obj (J.obj b) ≅ H.obj w) (i : a ⟶ b)
    (f : J.obj a ≅ r) (j : r ⟶ J.obj b) (d : p ≅ E.obj r) (e : p ≅ q)
    (h₁ : H.mapIso l = t.app b ≪≫ g) (h₂ : J.map i = f.hom ≫ j) :
    H.map (s.hom ≫ F.map i ≫ l.hom) =
      (H.mapIso s ≪≫ t.app a ≪≫ E.mapIso f ≪≫ d.symm ≪≫ e).hom ≫ e.inv ≫ d.hom ≫ E.map j ≫ g.hom := by
  have hl : H.map l.hom = (t.app b).hom ≫ g.hom := congrArg Iso.hom h₁
  have hn : H.map (F.map i) ≫ (t.app b).hom = (t.app a).hom ≫ E.map (J.map i) := t.hom.naturality i
  rw [H.map_comp,H.map_comp,hl,← Category.assoc (H.map (F.map i)),hn,h₂,E.map_comp]
  simp only [Iso.trans_hom,Category.assoc,Iso.hom_inv_id_assoc,Iso.symm_hom,Iso.inv_hom_id_assoc]
  rfl

def shiftC :
    (Lift.degree (ShC T) k).obj ((pullDerivedC u).obj (imageC A)) ≅ (pullC u).obj (Image.cohomology A.p A.i k) :=
  (Lift.degree (ShC T) k).mapIso (scalar A u) ≪≫ (Coefficients.cohomologyIso (Image.space T) k).app _ ≪≫
    (Rational.complexify _).mapIso (shift A u k) ≪≫
      ((Transfer.scalar (Image.map u)).app (Rational.higher A.p A.i k)).symm ≪≫
        (pullC u).mapIso (Rational.compareHigher A.p A.i k)

theorem cohomologyC :
    (Lift.degree (ShC T) k).map (derivedC A u) = (shiftC A u k).hom ≫ higherC A u k := by
  let B := A.change u
  exact route (Rational.scalarExtension (Image.space T)) (Lift.degree (ShC T) k) (Lift.degree (ShQ T) k)
    (Rational.complexify (Image.space T)) (Coefficients.cohomologyIso _ k) (scalar A u)
    (Rational.comparison B.p B.i) (Rational.compareHigher B.p B.i k) (derived A u)
    (shift A u k) (higher (pos A k) u) ((Transfer.scalar (Image.map u)).app _)
    ((pullC u).mapIso (Rational.compareHigher A.p A.i k)) (Coefficients.derived B.p B.i k) (cohomology A u k)

end SharpPeriods.RelativeBetti.BaseChange
