module

public import PeriodPureAtlas.Coordinates

@[expose] public section

/-! # Transport across an isomorphism of schemes and restriction to a fiber -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureAtlas
open Schemes

open PureSpan
variable {X Y : Space} {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]

namespace Two
variable {f g : R →ₐ[ℂ] L} (A : Two X f g)
def ofIso (e : X ≅ Y) : Two Y f g where
  l := A.l ≫ e.hom
  r := A.r ≫ e.hom
  o := A.o ≫ e.hom
  lo := inferInstanceAs (IsOpenImmersion (A.l.left ≫ e.hom.left))
  ro := inferInstanceAs (IsOpenImmersion (A.r.left ≫ e.hom.left))
  oo := inferInstanceAs (IsOpenImmersion (A.o.left ≫ e.hom.left))
  covered x := by
    obtain ⟨y,rfl⟩ := e.hom.left.surjective x
    rcases A.covered y with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact Or.inl ⟨w,rfl⟩
    exact Or.inr ⟨w,rfl⟩
  joint := by
    change range (e.hom.left ∘ A.o.left) = range (e.hom.left ∘ A.l.left) ∩ range (e.hom.left ∘ A.r.left)
    rw [range_comp,range_comp,range_comp,A.joint,image_inter e.hom.left.isEmbedding.injective]
  wl := by rw [←Category.assoc,A.wl]
  wr := by rw [←Category.assoc,A.wr]

end Two

variable {B : Space} (p : X ⟶ B) (b : Y ⟶ X) (x : Point B)

theorem fiber_empty [IsEmpty Y.left] : IsEmpty (pull (b ≫ p) x).left :=
  ⟨fun z => isEmptyElim ((pr₁ (b ≫ p) x).left z)⟩

theorem charted {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]
    {f g : R →ₐ[ℂ] L} [IsClosedImmersion b.left] [IsEmpty (pull (b ≫ p) x).left]
    [LocallyOfFiniteType (pr₂ p x).left] [IsSeparated (pr₂ p x).left] (A : Two (pull p x) f g) :
    ∃ T : Regions A.cover (pullMap p x b),Nonempty (PureSpan.Charts (T.covering (pr₂ p x)) f g) := by
  have := locallyFinite (pr₂ p x)
  have := separated (pr₂ p x)
  let T := A.cover.regions (pullMap p x b)
  exact ⟨T,⟨A.charts (pr₂ p x) T⟩⟩

end SharpPeriods.PureAtlas
