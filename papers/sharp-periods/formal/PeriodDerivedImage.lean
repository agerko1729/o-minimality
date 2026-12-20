module

public import PeriodDerivedImage.Nat

@[expose] public section

/-!
# Derived direct images and flasque resolutions of the relative cone
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

attribute [local instance] HasDerivedCategory.standard

structure Claims : Prop where
  flasque : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (K : Complex X),
    Flasque K.obj → IsIso ((unit f).app K)
  resolution : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) {A B : Sh X} (g : A ⟶ B) [Epi g]
    (K : Complex X) (_ : Flasque K.obj) (r : (atZero _).obj (kernel g) ⟶ K.obj) [QuasiIso r],
    Nonempty (relativeImage f g ≅ (Q Y).obj ((raw f).obj K))
  sheaves : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (K : CochainComplex (Sh X) ℕ)
    {A B : Sh X} (g : A ⟶ B) [Epi g] (_ : ∀ i, TopCat.Sheaf.IsFlasque (K.X i))
    (r : (atNatZero X).obj (kernel g) ⟶ K) [QuasiIso r] (k : ℕ),
    Nonempty ((cohomology Y k).obj (relativeImage f g) ≅ ((onNat f).obj K).homology k)

theorem verified : Claims where
  flasque := isIso_unit
  resolution := fun f _ _ g _ K u r _ => ⟨kernelImage f g K u r⟩
  sheaves := fun f K _ _ g _ u r _ k =>
    ⟨(cohomology _ k).mapIso (kernelNat f K g u r) ≪≫ positiveCohomology _ k⟩

end SharpPeriods.DerivedImage
