module

public import PeriodMixedLanguage

@[expose] public section

/-!
# Composition of strict comparison morphisms
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
  {A : Realization P d} {B : Realization Q d} {C : Realization R d}
  {X : Flags A l k} {Y : Flags B l k} {Z : Flags C l k}
  {f : arrow A B} {g : arrow B C} {a : higher P ⟶ higher Q} {b : higher Q ⟶ higher R}

theorem algebraic_identity (X : Flags A l k) :
    PerverseMorphisms.Algebraic (PerverseMorphisms.id A.L.connection) X X :=
  ⟨fun _ _ _ h => h,fun _ _ _ h => h⟩

theorem algebraic_comp (h : Algebraic f X Y) (i : Algebraic g Y Z) : Algebraic (comp f g) X Z :=
  ⟨fun j U _ v => i.1 j U (h.1 j U v),fun p U _ v => i.2 p U (h.2 p U v)⟩

theorem identity (X : Flags A l k) : Mixed (PerverseMorphisms.id A.L.connection) (𝟙 (higher P)) X X := by
  have e : Links A A (PerverseMorphisms.id A.L.connection) (𝟙 (higher P)) := by
    erw [Links,sol_id,CategoryTheory.Functor.map_id,Category.comp_id]
  have t := (links _ _ _ _).mpr e
  exact mixed _ _ X X t ((algebraic_iff _ _ _ _ t).mp (algebraic_identity X))

theorem compose (h : Mixed f a X Y) (i : Mixed g b Y Z) : Mixed (comp f g) (a ≫ b) X Z := by
  have u := (links A B f a).mp h.commutes
  have v := (links B C g b).mp i.commutes
  have e : Links A C (comp f g) (a ≫ b) := by
    unfold Links at *
    erw [sol_comp,CategoryTheory.Functor.map_comp,← Category.assoc,u,Category.assoc,v,Category.assoc]
  have t := (links _ _ _ _).mpr e
  exact mixed _ _ X Z t ((algebraic_iff _ _ _ _ t).mp (algebraic_comp h.steps i.steps))

end SharpPeriods.MixedEquivalence
