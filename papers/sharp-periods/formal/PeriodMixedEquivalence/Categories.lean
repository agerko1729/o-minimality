module

public import PeriodMixedEquivalence.Objects

@[expose] public section

/-!
# Rational local-system morphisms and algebraic horizontal morphisms form categories
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {d : ℤ} {l : ℕ} {k : ℕ → ℤ}

variable {X Y Z : Bundle S d l k} {R T V : Betti S d l k}

theorem downward {f : arrow X.A Y.A} {g : higher X.P ⟶ higher Y.P}
    (h : Mixed f g X.F Y.F) : OverQ X.A Y.A f ∧ Algebraic f X.F Y.F :=
  ⟨overQ _ _ _ _ h.stalks,h.steps⟩

theorem upward {f : arrow X.A Y.A} {g : higher X.P ⟶ higher Y.P}
    (h : Mixed f g X.F Y.F) : Preserves g X.F Y.F := (algebraic_iff _ _ _ _ h.commutes).mp h.steps

theorem correspondence (f : DHom X Y) : ∃! g,Mixed f.val g X.F Y.F :=
  (filtered_descend _ _ _).mpr f.property

theorem connection (g : QHom R T) : ∃! f,Mixed f g.val (realize R).F (realize T).F :=
  (filtered_lift _ _ _).mpr ((marked _ _ _).mp g.property)

instance : Category (Bundle S d l k) where
  Hom := DHom
  id X := ⟨_,downward (identity X.F)⟩
  comp f g := ⟨_,downward (compose (correspondence f).choose_spec.1 (correspondence g).choose_spec.1)⟩
  id_comp _ := Subtype.ext (Subtype.ext (Category.id_comp _))
  comp_id _ := Subtype.ext (Subtype.ext (Category.comp_id _))
  assoc _ _ _ := Subtype.ext (Subtype.ext (Category.assoc _ _ _))

instance : Category (Betti S d l k) where
  Hom := QHom
  id R := ⟨𝟙 _,(marked R R _).mpr (upward (X:=realize R) (Y:=realize R) (identity (realize R).F))⟩
  comp {R _ V} f g := ⟨f.val ≫ g.val,(marked R V _).mpr
    (upward (X:=realize R) (Y:=realize V) (compose (connection f).choose_spec.1 (connection g).choose_spec.1))⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

end SharpPeriods.MixedEquivalence
