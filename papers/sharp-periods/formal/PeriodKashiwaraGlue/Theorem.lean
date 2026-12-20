module

public import PeriodKashiwaraGlue.Middle

@[expose] public section

/-!
# Canonical weights at a puncture for nearby and vanishing data
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]



structure Open (N : End R V) (W M : Flag R V) : Prop where
  star : Relative N (KashiwaraGlue.star N W M) M
  direct : Data N LinearMap.id W M (shift M 2)
  zero : Data LinearMap.id N W M M
  image : Data N.rangeRestrict N.range.subtype W M (middleM N M)
  kernel : ∀ k,openShriek N W M k⊓N.ker=M k⊓N.ker
  cokernel : ∀ k,N.range ⊔ openStar N W M k=N.range ⊔ M (k-2)
  strict : ∀ k,(M k).map N=M (k-2)⊓N.range → (openShriek N W M k).map N=openStar N W M k⊓N.range
  intermediate : ∀ k,middle N W M k=(openStar N W M k).comap N.range.subtype

structure Claims : Prop where
  canonical : ∀ {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
    {f : V →ₗ[R] E} {g : E →ₗ[R] V} {W M : Flag R V} {P : Flag R E},Data f g W M P →
    ∀ L,Support f g W L ∧ Relative (f.comp g) L P ↔ L=glue f g W P
  graded : ∀ {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
    {f : V →ₗ[R] E} {g : E →ₗ[R] V} {W M : Flag R V} {P : Flag R E},Data f g W M P →
    ∀ k j,glue f g W P k=(W (k-1)).map f ⊔ supported g W P k ∧
      (glue f g W P k ⊓ P j).map g ⊔ W (k-2)=(W (k-1) ⊓ M j).map (g.comp f) ⊔ W (k-2)
  extensions : ∀ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {N : End R V}
    {W M : Flag R V},Relative N W M → Open N W M

theorem verified : Claims :=
  ⟨fun h _ => ⟨fun u => unique h u.1 u.2,fun e => e.symm ▸ ⟨h.support,h.relative⟩⟩,
    fun h k j => ⟨h.sharper k,h.graded_image k j⟩,
    fun h => ⟨h.star_relative,h.starData,h.shriekData,h.middleData,h.kernel,h.cokernel,h.strict,middle_star _ _ _⟩⟩


end SharpPeriods.KashiwaraGlue
