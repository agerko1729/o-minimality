module

public import PeriodRelativeBettiExact.Tubes
public import PeriodRelativeBettiExact.Triangle

@[expose] public section

/-!
# The rational derived direct image triangle computes the long exact sequence
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape CategoryTheory.Pretriangulated
open AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [LocallyOfFiniteType S.hom]

local notation "ι" => DerivedCategory.Plus.ι (C := ShQ S)
local notation "E" => embeddingUpNat.extendFunctor (ShQ S)
local notation "H" => DerivedCategory.homologyFunctor (ShQ S)
local notation "Q" => DerivedCategory.Q (C := ShQ S)

namespace Node

variable (A : Node S)

abbrev derived := (ι).obj (Rational.image A.p A.i)
abbrev singular := LocalSystem.sheaves A.space
abbrev iso := (LocalSystem.tubeSheaves A.p A.i).symm
abbrev projection : A.derived ≅ (Q).obj ((E).obj (Rational.model A.p A.i)) :=
  (ι).mapIso (Rational.scheme A.p A.i) ≪≫
    (DerivedCategory.Plus.QCompιIso (ShQ S)).app (Rational.positive (Rational.model A.p A.i))

def resolution : A.derived ≅ (Q).obj ((E).obj A.singular) :=
  A.projection ≪≫ (Q).mapIso ((E).mapIso A.iso)

def groups (k : ℕ) : (H k).obj A.derived ≅ A.singular.homology k :=
  Rational.schemeCohomology A.p A.i k ≪≫ (homologyFunctor _ _ k).mapIso A.iso

omit [LocallyOfFiniteType S.hom] in
private theorem project_groups (k : ℕ) :
    (Rational.schemeCohomology A.p A.i k).hom =
      (H k).map A.projection.hom ≫ (Snake.degrees ((E).obj (Rational.model A.p A.i)) k).hom ≫
        (Snake.hv (Rational.model A.p A.i) k).hom := by
  erw [projection,Iso.trans_hom,Functor.map_comp,Category.assoc]
  rfl

theorem resolution_groups (k : ℕ) :
    (H k).map A.resolution.hom ≫ (Snake.degrees ((E).obj A.singular) k).hom ≫ (Snake.hv A.singular k).hom =
      (A.groups k).hom := by
  have he : (H k).map ((Q).map ((E).map A.iso.hom)) ≫
      (Snake.degrees ((E).obj A.singular) k ≪≫ Snake.hv A.singular k).hom =
        (Snake.degrees ((E).obj (Rational.model A.p A.i)) k ≪≫ Snake.hv (Rational.model A.p A.i) k).hom ≫
          homologyMap A.iso.hom k :=
    Trio.Model.two_squares ((DerivedCategory.homologyFunctorFactors _ k).hom.naturality ((E).map A.iso.hom))
      (extendHomologyIso_hom_naturality A.iso.hom embeddingUpNat rfl)
  change (H k).map (A.projection.hom ≫ (Q).map ((E).map A.iso.hom)) ≫
      (Snake.degrees ((E).obj A.singular) k ≪≫ Snake.hv A.singular k).hom =
        (Rational.schemeCohomology A.p A.i k).hom ≫ homologyMap A.iso.hom k
  erw [Functor.map_comp,Category.assoc,he,project_groups A k,Category.assoc]
  rfl

end Node

namespace Triple

variable (A : Triple S)

def model : A.resolved.Model where
  obj i := (A.node i).derived
  iso i := (A.node i).resolution

abbrev triangle := A.model.triangle

theorem distinguished : A.triangle ∈ distTriang (DerivedCategory (ShQ S)) := A.model.distinguished

theorem bridge (j : Degree) : A.model.bridge j ≪≫ A.identified j = (A.position j).model := by
  apply Iso.ext
  have ht : (A.model.bridge j).hom = ((A.node j.tag).groups j.k).hom := (A.node j.tag).resolution_groups j.k
  rw [Iso.trans_hom,ht]
  exact Category.assoc _ _ _

theorem computes (j : Degree) : A.model.arrow j = A.arrow j := by
  have he := Trio.Model.two_squares (A.model.computes j) (A.sheafified j)
  rw [bridge,bridge] at he
  exact (Iso.eq_comp_inv _).mpr he

theorem connecting (k : ℕ) :
    DerivedCategory.HomologySequence.δ A.triangle k (k+1:ℕ) (by omega) = A.arrow ⟨.part,k⟩ :=
  A.computes ⟨.part,k⟩

end Triple

end SharpPeriods.RelativeBetti.LongExact
