module

public import PeriodRelativeBettiBaseChange.Strata
public import PeriodRelativeBettiRealization.Strata
public import PeriodRelativeBettiExact.Fiber

@[expose] public section

/-!
# The regular left module with comparison to perverse cohomology of the pulled-back original cone
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes
open scoped Schemes Geometric AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

namespace Regular

variable {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
  (A : Node S) (u : T ⟶ S) (h : Computes A u) (hg : Local.Stable (A.change u).space) (k : ℕ) (d : ℤ)

abbrev P := (pos (A.change u) k).pair hg
abbrev represented := PerversePeriods.Realization (P A u hg k) d

abbrev range := Perverse.rangeQ (A.change u).p (A.change u).i hg (PerversePeriods.boundedBy (P A u hg k))

abbrev source := (Perverse.derivedExtension (Image.space T)).obj
  ((PerverseLift.carry (baseQ A u h) (range A u hg k)).image d (k+d))

def toRestricted : source A u h hg k d ≅ PerversePeriods.source (P A u hg k) d :=
  (Perverse.derivedExtension (Image.space T)).mapIso (PerverseLift.lift (baseQ A u h) (range A u hg k) d (k+d))

variable {A u hg k d}

def comparison (D : represented A u hg k d) :
    source A u h hg k d ≅ (shiftFunctor _ d).obj (DerivedCategory.Q.obj (AnalyticDR.complex D.L.connection)) :=
  toRestricted A u h hg k d ≪≫ D.comparison

variable (A u hg k d)

section
variable {M : T.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (L : AlgebraicBundle.DModule M)

abbrev Comparison := source A u h hg k d ≅ (shiftFunctor _ d).obj (DerivedCategory.Q.obj (AnalyticDR.complex L.connection))

def unpack (r : AlgebraicBundle.RegularSingular L.connection) (e : Comparison A u h hg k d L) :
    represented A u hg k d where
  M := M
  L := L
  regular := r
  comparison := (toRestricted A u h hg k d).symm ≪≫ e

theorem recovers (r : AlgebraicBundle.RegularSingular L.connection) (e : Comparison A u h hg k d L) :
    comparison h (unpack A u h hg k d L r e) = e := Iso.self_symm_id_assoc _ _

end

variable {A u hg k d} (D E : represented A u hg k d)

def Corresponds (e : D.M ≅ E.M) := AlgebraicBundleAction.Isomorphism E.L D.L e ∧
  ∃ w : RationalMorphism.Flat E.L.connection D.L.connection e.hom,
    (comparison h D).hom ≫ (shiftFunctor _ d).map (DerivedCategory.Q.map (AnalyticComparison.chain w)) =
      (comparison h E).hom

theorem iff_change (e : D.M ≅ E.M) : Corresponds h D E e ↔ D.Corresponds E e := by
  unfold Corresponds PerversePeriods.Realization.Corresponds PerversePeriods.Realization.Commutes
  apply and_congr_right
  intro _
  apply exists_congr
  intro w
  unfold comparison
  rw [Iso.trans_hom,Iso.trans_hom,Category.assoc,cancel_epi]

theorem unique : ∃! e : D.M ≅ E.M,Corresponds h D E e := by
  simp only [iff_change]
  exact D.compare E

theorem agreement (e : D.M ≅ E.M) : Corresponds h D E e ↔ D.Matches E e :=
  (iff_change h D E e).trans (PerversePeriods.Realization.corresponds_iff e)

variable (A u hg k d)

def canonical := comparison h (PerversePeriods.canonical (P A u hg k) d)

end Regular

end SharpPeriods.RelativeBetti.BaseChange
