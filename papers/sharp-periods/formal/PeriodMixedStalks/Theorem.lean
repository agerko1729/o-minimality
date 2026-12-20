module

public import PeriodMixedStalks.Mixed

@[expose] public section

/-!
# Strict comparison on algebraic sections and all scheme stalks
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle GeometricPeriods HodgeBundles PerversePeriods
open PerverseMorphisms (arrow Flags response Mixed)
open RelativeBetti.Coefficients (higher)

structure Claims : Prop where
  mixed : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d : ℤ} {l k}
    (A : Realization P d) (B : Realization Q d) (H : Flags A l k) (J : Flags B l k),
    (∀ f g, Mixed f g H J → Filtered f H J) ∧
    (∀ g, (∃! f, Mixed f g H J ∧ Filtered f H J) ↔ PerverseMorphisms.Preserves g H J) ∧
    (∀ f, (∃! g, Mixed f g H J ∧ Filtered f H J) ↔
      PerverseMorphisms.OverQ A B f ∧ PerverseMorphisms.Algebraic f H J)
  image : ∀ {S : Schemes.Space} [Smooth S.hom] {M N : S.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N} (f : M ⟶ N), RationalMorphism.Flat G F f →
    (∀ x : Schemes.Point S, Module.Free (ring x) (Cokernel f (Schemes.origin x))) ∧
    ∀ (U : S.left.Opens), IsAffineOpen U → ∀ v, v ∈ (Map.app f U).range ↔ belongs f v
  exact : ∀ {S : Schemes.Space} [Smooth S.hom] {M N L : S.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L]
    (f : M ⟶ N) (g : N ⟶ L), f ≫ g = 0 →
    (∀ x : Schemes.Point S, Exact (Map.fiber f x) (Map.fiber g x)) →
    (∀ s, Exact (Map.stalk f s) (Map.stalk g s)) ∧
    (∀ U : S.left.Opens, IsAffineOpen U → Exact (Map.app f U) (Map.app g U)) ∧
    ∀ X Y A B, Result f X Y A B →
      (∀ s, partImage f X Y s = step s A ⊓ step s B ⊓ (Map.stalk g s).ker) ∧
      ∀ U : S.left.Opens, IsAffineOpen U →
        (piece X U ⊓ piece Y U).map (Map.app f U) = piece A U ⊓ piece B U ⊓ (Map.app g U).ker

theorem verified : Claims where
  mixed _ _ _ _ := ⟨fun _ _ h => mixed h, fun _ => existence, fun _ => descent⟩
  image f h := ⟨free_cokernel h,fun _ => affine_image f h⟩
  exact f g h e := ⟨exact_stalks f g h e,fun _ => exact_affine f g h e,
    fun X Y A B t => Result.exact f X Y A B g t h e⟩

end SharpPeriods.MixedStalks
