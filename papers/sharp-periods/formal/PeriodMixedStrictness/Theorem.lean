module

public import PeriodMixedStrictness.Comparison

@[expose] public section

/-!
# Filter compatibility for mixed Hodge realizations of relative cohomology
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry GeometricPeriods HodgeBundles
open Hodge.Decomposition RationalHodge
open scoped AlgebraicGeometry Schemes

structure Claims : Prop where
  image : ∀ {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
    {l k} (H : Opposed V l k) (J : Opposed T l k) (f : V →ₗ[ℂ] T),
    Preserves H J f → ∀ n ≤ l, ∀ p, (H.F p ⊓ H.W n).map f = J.F p ⊓ J.W n ⊓ f.range
  baseChange : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
    (D : Image P) {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth),
    Graded D.identify B → ∀ x i p, (B.H i (index D B i p)).space D.identify x =
      W D B x i.castSucc ⊔ (W D B x i.succ ⊓ F D B x p)
  strict : ∀ {S S' : Schemes.Space} [Smooth S.hom] [Smooth S'.hom] {P : Pair S} {Q : Pair S'} {l k}
    (H : System P l k) (J : System Q l k) s t f, Filtered H J s t f → Strict H J s t f
  comparison : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l k} (H J : System P l k),
    AlgebraicBundle.RegularSingular H.D.F → AlgebraicBundle.RegularSingular J.D.F →
    ((∃! e, Matches H J e) ↔ Compatible H J) ∧
    ∀ e, GeometricComparison.IsComparison J.D H.D e → (Matches H J e ↔ Included H J e)
  rational : RationalHodge.Claims

theorem verified : Claims where
  image := fun _ _ _ h => joint h
  baseChange := fun D => @fiber _ _ _ D
  strict := fun _ _ _ _ _ h => strict h
  comparison := fun _ _ a b => ⟨comparison a b,fun _ h => iff_included h⟩
  rational := RationalHodge.verified

end SharpPeriods.MixedStrictness
