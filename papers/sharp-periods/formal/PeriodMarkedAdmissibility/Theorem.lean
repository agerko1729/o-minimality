module

public import PeriodMarkedAdmissibility.Variation
public import PeriodMixedLanguage.Theorem
public import PeriodHodgeWeights.Theorem

@[expose] public section

/-!
# Canonical filtrations and both admissibility conditions for the marked line
-/

noncomputable section

namespace SharpPeriods.MarkedAdmissibility

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]
open AlgebraicBundle (Op)
open MarkedVariation (frame system G a)
open RelativeBetti.Monodromy (forms)


variable {d : ℤ} (D : PerversePeriods.Realization (pair M) d)
open HodgeWeights (Flag Realizes)
open HodgeBundles (Part)

def UniqueStep (Z : Flag (pair M)) : Prop :=
  ∃ Y : Part D.image.M,Realizes D.image Z Y ∧
    ∀ Y',Realizes D.image Z Y' → Y'≤Y ∧ Y≤Y'

theorem unique_step (Z : Flag (pair M)) (v : HodgeFlags.Step D.image Z) : UniqueStep M D Z := by
  obtain ⟨Y,h⟩ := (HodgeFlags.criterion _ _).mp v
  exact ⟨Y,h,fun Y' e => ⟨(HodgeWeights.inclusions _ _ e h).mpr le_rfl,(HodgeWeights.inclusions _ _ h e).mpr le_rfl⟩⟩

structure Result : Prop where
  algebraic : MixedFlags.Accepted (system M) D
  comparison : ∃ Z,MixedLanguage.extract D Z=system M
  hodge : ∀ p,UniqueStep M D ((system M).G p)
  weight : ∀ i,UniqueStep M D ((system M).W i)
  admissible : BoundaryMixed.Both (system M) D
  discs : ∀ (C : AlgebraicBundle.Chart D.image.M) (g : RelativeBetti.DiscMonodromy.Germ C.ring),
    BoundaryMixed.covered (system M) D C g.germ ∧ BoundaryMixed.DiscResult (system M) D C g

theorem result : Result M D := by
  obtain ⟨v,b⟩ := admissible M D
  exact ⟨v,(MixedLanguage.characterization _ D D).mp v,
    fun p => unique_step M D _ (v.filtered.step p),fun i => unique_step M D _ (BoundaryMixed.weight _ v i),
    b,fun C g => ⟨(adapted M).covered D C v g,BoundaryMixed.disc_result _ _ v C g⟩⟩

def Claims : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra ℂ B] [Smooth (affine B).hom]
    {n m : ℕ} {P : Poles B n} (M : Marks P m) (d : ℤ),
    MarkedScheme.Result M ∧ (∀ x,MarkedVariation.Result M x) ∧
      Result M (PerversePeriods.canonical (pair M) d) ∧ ∀ A : PerversePeriods.Realization (pair M) d,Result M A

theorem verified : Claims := fun M _ =>
  ⟨MarkedScheme.result M,MarkedVariation.result M,result M _,result M⟩


end SharpPeriods.MarkedAdmissibility
