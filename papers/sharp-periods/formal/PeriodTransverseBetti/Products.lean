module

public import PeriodTransverseBetti.Normalized

@[expose] public section

/-!
# Local products of the pair persist under base change
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Cycles.Transport
open scoped AlgebraicGeometry Schemes Topology Classical

section
variable {S T X Y : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
  {B : Bundle S X} {D : Bundle T Y} {θ : S → T} (a : Schemes.BaseChange B D θ)
  {U : Set T} (L : Product D U)
def product : Product B (θ ⁻¹' U) where
  Model := L.Model
  relative := L.relative
  iso s hs := (L.iso (θ s) hs).trans (a.point s).symm
  preserves s hs x := by
    let y := L.iso (θ s) hs x
    let z := (a.point s).symm y
    have he : a.proj z.val = y.val := congrArg Subtype.val ((a.point s).apply_symm_apply y)
    change x ∈ L.relative ↔ z.val ∈ B.boundary s
    rw [a.relative _ _ z.2,he]
    exact L.preserves _ hs x
  projection := ⟨fun z => L.projection ⟨(θ z.val.1,a.proj z.val.2),z.prop.1,a.maps _ z.prop.2⟩,
    L.projection.continuous.comp (((a.base.comp continuous_subtype_val.fst).prodMk
      (a.proj.continuous.comp continuous_subtype_val.snd)).subtype_mk _)⟩
  inverse s hs x := L.inverse (θ s) hs (a.point s x)

theorem product_joint (h : L.Joint) : (product a L).Joint := by
  let f : ↥(θ ⁻¹' U) → ↥U := fun x => ⟨θ x.val,x.prop⟩
  have hc : Continuous f := (a.base.comp continuous_subtype_val).subtype_mk _
  have hp := h.comp (hc.prodMap (continuous_id : Continuous (id : L.Model → L.Model)))
  exact a.lift.continuous.comp (((continuous_subtype_val.comp continuous_fst).prodMk hp).subtype_mk _)
end
variable {X Y : Schemes.Space} [Smooth Y.hom] (P : GeometricPeriods.Pair Y) (f : X ⟶ Y)
theorem products [LocallyOfFiniteType X.hom] (h : P.space.Trivializes) :
    (RelativeBetti.family (Schemes.pr₂ P.p f) (Schemes.pullMap P.p f P.i)).Trivializes := by
  intro x
  obtain ⟨U,L,hU,hL⟩ := h (Schemes.along f x)
  let a := Schemes.geometric P.p P.i f
  exact ⟨_,product a L,a.base.continuousAt hU,product_joint a L hL⟩

theorem local_products [Smooth X.hom] (h : P.space.Trivializes) : MixedInverseImage.Stable P f := .inl (products P f h)

end
end SharpPeriods.TransverseBetti
