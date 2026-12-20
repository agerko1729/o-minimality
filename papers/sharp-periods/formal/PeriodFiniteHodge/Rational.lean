module

public import PeriodFiniteHodge.Polarization

@[expose] public section

/-!
# Rationality and the integer weight of the constructed variation
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open Hodge RationalHodge
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {L : Set V} {M : Set T}

theorem bot_rational : Rational L (⊥ : Submodule ℂ V) := by
  apply top_unique
  intro a _
  rw [show a = 0 from Subtype.ext a.property]
  exact Submodule.zero_mem _

theorem top_rational (h : Full L) : Rational L (⊤ : Submodule ℂ V) := by
  let f := LinearMap.codRestrict (⊤ : Submodule ℂ V) LinearMap.id (fun _ => Submodule.mem_top)
  have he : within L (⊤ : Submodule ℂ V) = f '' L := by
    ext a
    exact ⟨fun e => ⟨a.val,e,rfl⟩,by rintro ⟨b,hb,rfl⟩; exact hb⟩
  unfold Rational
  rw [he,← Submodule.map_span,spans h,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr fun a => ⟨a.val,rfl⟩

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle HodgeBundles Hodge.Decomposition
open scoped Schemes AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
variable (a : ℤ) (x : Schemes.Point S) (i : Fin 1)

variable (E : Form P)

theorem rational : RationalData (MixedComparison.data (graded D a E)) where
  rational x j := by
    apply (rational_iff _ _).mp
    change Rational _ (weight D.identify (filtration D a) x j)
    rcases (show j = (0 : Fin 1).castSucc ∨ j = (0 : Fin 1).succ by fin_cases j <;> decide) with rfl | rfl
    · rw [low]; exact bot_rational
    change Rational _ (above D a x 0)
    rw [above,high_eq]
    exact top_rational (P.lattice.full x)
  conjugation x i := by
    rw [← fraction_eq]
    exact fractions_fixed (full D a x i)
  values x i := by
    rw [← fraction_eq]
    exact (good D a x i E).rational

def system : MixedStrictness.System P 1 (fun _ => 2*a) where
  D := D
  depth := depth
  B := filtration D a
  graded := graded D a E
  rational := rational D a E
  indexed := ⟨by omega,fun _ => add_zero _⟩

include E in
theorem polarized : D.Graded := ⟨_,_,_,⟨graded D 0 E⟩⟩

end SharpPeriods.FiniteHodge
