module

public import PeriodRelativeBettiCoefficients.Square

@[expose] public section

/-!
# Comparing the cohomology maps induced by transformations of exact functors
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
open Rational (sh mapIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  (F : A ⥤ B) (G : B ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

abbrev onNat := F.mapHomologicalComplex sh

theorem commute {K L : CochainComplex A ℕ} (u : K ⟶ L) (n : ℕ) :
    homologyMap ((onNat F).map u) n ≫ (mapIso F L n).hom =
      (mapIso F K n).hom ≫ F.map (homologyMap u n) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ sh n).map u) F

theorem commute_inv {K L : CochainComplex A ℕ} (u : K ⟶ L) (n : ℕ) :
    F.map (homologyMap u n) ≫ (mapIso F L n).inv =
      (mapIso F K n).inv ≫ homologyMap ((onNat F).map u) n :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ sh n).map u) F

def after (K : CochainComplex A ℕ) (n : ℕ) := mapIso G ((onNat F).obj K) n ≪≫ G.mapIso (mapIso F K n)

variable (F' : A ⥤ C) (G' : C ⥤ D)
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

theorem compare (t : F ⋙ G ⟶ F' ⋙ G') (K : CochainComplex A ℕ)
    (a : (onNat G).obj ((onNat F).obj K) ⟶ (onNat G').obj ((onNat F').obj K))
    (n : ℕ) (ha : a.f n = t.app (K.X n)) :
    homologyMap a n ≫ (after F' G' K n).hom = (after F G K n).hom ≫ t.app (K.homology n) :=
  square (K.sc n) F G F' G' t ((shortComplexFunctor _ sh n).map a) ha

theorem swap (t : F ⋙ G ⟶ F' ⋙ G') (K : CochainComplex A ℕ)
    (a : (onNat G).obj ((onNat F).obj K) ⟶ (onNat G').obj ((onNat F').obj K))
    (n : ℕ) (ha : a.f n = t.app (K.X n)) :
    (mapIso G ((onNat F).obj K) n).inv ≫ homologyMap a n ≫ (mapIso G' ((onNat F').obj K) n).hom =
      G.map (mapIso F K n).hom ≫ t.app (K.homology n) ≫ G'.map (mapIso F' K n).inv := by
  have h := compare F G F' G' t K a n ha
  unfold after at h
  simp only [Iso.trans_hom,Functor.mapIso_hom,Category.assoc] at h
  rw [← cancel_epi (mapIso G ((onNat F).obj K) n).hom,Iso.hom_inv_id_assoc,← reassoc_of% h]
  simp

end SharpPeriods.RelativeBetti.Coefficients
