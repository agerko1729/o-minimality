module

public import PeriodMixedEquivalence.Faithful

@[expose] public section

/-!
# Recovery of a variation with the identity map on its rational local system
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
variable {X Y Z : Bundle S d l k} {R T V : Betti S d l k}

theorem restored (R : Betti S d l k) : (read (realize R)).T = R.T :=
  MixedLanguage.recover _ _ _

def undo (R : Betti S d l k) : read (realize R) ≅ R where
  hom := ⟨𝟙 (higher R.P),by
    change MixedFlags.Compatible ((read (realize R)).T : MixedFlags.System R.P l k) R.T (𝟙 _)
    rw [restored]
    exact (show QHom R R from 𝟙 R).property⟩
  inv := ⟨𝟙 (higher R.P),by
    rw [restored]
    exact (show QHom R R from 𝟙 R).property⟩
  hom_inv_id := Subtype.ext (Category.id_comp _)
  inv_hom_id := Subtype.ext (Category.id_comp _)

theorem undo_natural (g : R ⟶ T) : descent (lift g) ≫ (undo T).hom = (undo R).hom ≫ g := by
  apply Subtype.ext
  change (descent (lift g)).val ≫ 𝟙 (higher T.P) = 𝟙 (higher R.P) ≫ g.val
  exact (Category.comp_id _).trans ((value g).trans (Category.id_comp _).symm)

def counit : realization S d l k ⋙ comparison S d l k ≅ 𝟭 _ :=
  NatIso.ofComponents undo undo_natural

end SharpPeriods.MixedEquivalence
