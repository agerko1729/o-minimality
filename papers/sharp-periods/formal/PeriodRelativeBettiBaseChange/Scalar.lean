module

public import PeriodRelativeBettiBaseChange.Derived
public import PeriodRelativeBettiBaseChange.Complex
public import PeriodRelativeBettiRational.Compare

@[expose] public section

/-!
# Base change for the complex relative cone through the rational comparison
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

abbrev ShC (S : Space) := Transfer.SComp (Image.space S)
abbrev pullC : ShC S ⥤ ShC T := Transfer.retC (Image.map u)
instance : (pullC u).Additive := Modules.additive ℂ (Image.map u)
instance : PreservesFiniteLimits (pullC u) := Modules.left_exact ℂ (Image.map u)
instance : PreservesFiniteColimits (pullC u) := Transfer.instPreservesFiniteColimitsSCompRetC (Image.map u)

abbrev pullDerivedC := Lift.through (pullC u)
abbrev imageC : DerivedCategory.Plus (ShC S) := Image.image A.p A.i

def scalar : (pullDerivedC u).obj (imageC A) ≅ (Rational.scalarExtension (Image.space T)).obj ((pullDerived u).obj (image A)) :=
  (pullDerivedC u).mapIso (Rational.comparison A.p A.i).symm ≪≫ Transfer.coeffDerived (Image.map u) (model A)

def derivedC : (pullDerivedC u).obj (imageC A) ⟶ imageC (A.change u) :=
  (scalar A u).hom ≫ (Rational.scalarExtension (Image.space T)).map (derived A u) ≫
    (Rational.comparison (A.change u).p (A.change u).i).hom

theorem complex_iso (h : Computes A u) : IsIso (derivedC A u) := by
  let F := Rational.scalarExtension (Image.space T)
  let e := @asIso _ _ _ _ (derived A u) (derived_iso A u h)
  exact (scalar A u ≪≫ F.mapIso e ≪≫ Rational.comparison (A.change u).p (A.change u).i).isIso_hom

theorem both (h : Computes A u) : IsIso (derived A u) ∧ IsIso (derivedC A u) :=
  ⟨derived_iso A u h,complex_iso A u h⟩

theorem proper_both [IsProper A.p.left] : IsIso (derived A u) ∧ IsIso (derivedC A u) :=
  both A u (proper_computes A u)

theorem open_both (h : Topology.IsOpenEmbedding (along u)) : IsIso (derived A u) ∧ IsIso (derivedC A u) :=
  both A u (opened_computes A u h)

def higherC (n : ℕ) : (pullC u).obj (Image.cohomology A.p A.i n) ⟶
    Image.cohomology (A.change u).p (A.change u).i n :=
  (pullC u).map (Rational.compareHigher A.p A.i n).inv ≫
    ((Transfer.scalar (Image.map u)).app _).hom ≫
      (Rational.complexify (Image.space T)).map (higher (pos A n) u) ≫
        (Rational.compareHigher (A.change u).p (A.change u).i n).hom

theorem higherC_iso (n : ℕ) (h : IsIso (higher (pos A n) u)) : IsIso (higherC A u n) :=
  ((pullC u).mapIso (Rational.compareHigher A.p A.i n).symm ≪≫
    (Transfer.scalar (Image.map u)).app _ ≪≫ (Rational.complexify (Image.space T)).mapIso (@asIso _ _ _ _ _ h) ≪≫
      Rational.compareHigher (A.change u).p (A.change u).i n).isIso_hom

end SharpPeriods.RelativeBetti.BaseChange
