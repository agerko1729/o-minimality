module

public import PeriodMixedEquivalence.Strict

@[expose] public section

/-!
# Equivalence for geometric filtered left modules and realizable Betti variations
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {d : ℤ} {l : ℕ} {k : ℕ → ℤ}

variable (S d l k)

structure Comparison : Prop where
  equivalence : ∃ E : Bundle S d l k ≌ Betti S d l k,
    E.functor = comparison S d l k ∧ E.inverse = realization S d l k ∧
      HEq E.unitIso (unit (S:=S) (d:=d) (l:=l) (k:=k)) ∧
      HEq E.counitIso (counit (S:=S) (d:=d) (l:=l) (k:=k))
  objects : ∀ R : Betti S d l k, read (realize R) = R
  unique : ∀ (X : Bundle S d l k) (u : X ≅ realize (read X)),
    Matches u.hom (𝟙 (higher X.P)) ↔ u = compare X
  strict : ∀ (R T : Betti S d l k) (g : R ⟶ T) (f : realize R ⟶ realize T),
    Matches f g.val ↔ f = lift g
  morphisms : ∀ (X Y : Bundle S d l k) (f : X ⟶ Y) (g : higher X.P ⟶ higher Y.P),
    Matches f g ↔ (descent f).val = g

def Claims : Prop := ∀ (S : Schemes.Space) [Smooth S.hom] (d : ℤ) (l : ℕ) (k : ℕ → ℤ),Comparison S d l k

theorem verified : Claims := fun _ _ _ _ _ =>
  ⟨⟨equivalence,rfl,rfl,HEq.rfl,HEq.rfl⟩,recovery,unique_comparison,fun _ _ => strict,fun _ _ => match_iff⟩

end SharpPeriods.MixedEquivalence
