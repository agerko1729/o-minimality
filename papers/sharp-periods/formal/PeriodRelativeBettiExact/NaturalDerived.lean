module

public import PeriodRelativeBettiExact.Derived
public import PeriodRelativeBettiExact.Morphism
public import PeriodRelativeBettiExact.Natural

@[expose] public section

/-!
# The triangle map for a morphism of scheme pairs induces its cohomology pullbacks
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
  {A B : Triple S} (f : A.Hom B)

def raw (t : Tag) : B.localRow t ⟶ A.localRow t where
  app U := (cochainFunctor ℚ).map ((f.link t).tube U.unop).op
  naturality U V a := by
    have h := (f.link t).enlarge V.unop (leOfHom a.unop)
    exact ((cochainFunctor ℚ).map_comp _ _).symm.trans
      (((cochainFunctor ℚ).congr_map (congrArg Quiver.Hom.op h)).trans ((cochainFunctor ℚ).map_comp _ _))

def rows : B.rows.Map A.rows where
  app t := transposed (f.raw t)
  first := HomologicalComplex.Hom.ext (funext fun k => NatTrans.ext (funext fun U =>
    HomologicalComplex.congr_hom ((f.tube U.unop).cochains ℚ).comm₁₂ k))
  second := HomologicalComplex.Hom.ext (funext fun k => NatTrans.ext (funext fun U =>
    HomologicalComplex.congr_hom ((f.tube U.unop).cochains ℚ).comm₂₃ k))

abbrev resolved := f.rows.push (Rational.sheaf (Image.space S))

theorem presheaf (j : Degree) :
    (f.operation j).map ≫ (A.opening j).hom = (B.opening j).hom ≫ f.rows.groups j := by
  refine NatTrans.ext (funext fun U => ?_)
  exact f.rows.via ((CategoryTheory.evaluation (OpensOp S) Rational.ModQ).obj U) j

theorem sheafified (j : Degree) :
    f.resolved.groups j ≫ (A.identified j).hom =
      (B.identified j).hom ≫ (Rational.sheaf (Image.space S)).map (f.operation j).map := by
  let F := Rational.sheaf (Image.space S)
  have he : f.rows.groups j ≫ (A.opening j).inv = (B.opening j).inv ≫ (f.operation j).map := by
    rw [Iso.comp_inv_eq,Category.assoc,f.presheaf,Iso.inv_hom_id_assoc]
  change (f.rows.push F).groups j ≫ (A.rows.via F j).hom ≫ F.map (A.opening j).inv =
    ((B.rows.via F j).hom ≫ F.map (B.opening j).inv) ≫ F.map (f.operation j).map
  rw [← Category.assoc,f.rows.via,Category.assoc,← F.map_comp,he,F.map_comp,Category.assoc]

def triangle : B.triangle ⟶ A.triangle := f.resolved.transfer B.model A.model

abbrev derived (t : Tag) := f.resolved.derived B.model A.model t

theorem components : f.triangle.hom₁ = f.derived .rel ∧ f.triangle.hom₂ = f.derived .whole ∧
    f.triangle.hom₃ = f.derived .part := f.resolved.components _ _

theorem computes (j : Degree) :
    (DerivedCategory.homologyFunctor (ShQ S) j.k).map (f.derived j.tag) = (f.operation j).higher := by
  have he := Trio.Model.two_squares (f.resolved.cohomology B.model A.model j) (f.sheafified j)
  rw [Triple.bridge,Triple.bridge] at he
  exact (Iso.eq_comp_inv _).mpr he

end Triple.Hom

end SharpPeriods.RelativeBetti.LongExact
