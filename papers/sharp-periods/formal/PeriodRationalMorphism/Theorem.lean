module

public import PeriodRationalMorphism.Equivalence

@[expose] public section

/-!
# The dual solution functor is fully faithful on connections with definable frames
-/

namespace SharpPeriods.RationalMorphism

open Set Function Filter AlgebraicBundle RationalEtale RationalTransport

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
def Claims : Prop :=
  ∀ (X : Schemes.Space) [Smooth X.hom] (M N : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    (F : Connection M) (G : Connection N),
    (DefinableFrames F → DefinableFrames G →
      Bijective (fun f : {f : N ⟶ M // Flat F G f} =>
        (⟨dual f.val,flat_iff.mp f.prop⟩ : {e : Family M N // Preserves F G e}))) ∧
    (Rational F → RegularSingular G → ∀ e : RationalTransport.Iso F G,
      ∃! A : N ≅ M, Identifies e A ∧ Flat F G A.hom ∧ Flat G F A.inv)

theorem verified : Claims :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨fully_faithful,fun hf hg e => regular_iso e hf hg⟩

end
end SharpPeriods.RationalMorphism
