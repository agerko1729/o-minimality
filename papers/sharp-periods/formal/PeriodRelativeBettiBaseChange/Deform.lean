module

public import PeriodRelativeBettiNerve.Deform

@[expose] public section

/-!
# Neighborhood deformations preserving a second marked locus
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open Set Topology unitInterval

namespace Marked

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Deformation (A U W M : Set X) extends Hyperdescent.Deformation A U W where
  marked : ∀ t x, x.val ∈ M → H (t,x) ∈ M

def Deforms (A M : Set X) := ∃ U, IsOpen U ∧ A ⊆ U ∧ Nonempty (Deformation A U univ M)

variable {A U W M : Set X}

theorem Deformation.subset (H : Deformation A U W M) : U ⊆ W := fun x h =>
  (congrArg (· ∈ W) (H.start ⟨x,h⟩)).mp (H.within 0 ⟨x,h⟩)

theorem Deforms.shrink (h : Deforms A M) (hw : IsOpen W) (he : A ⊆ W) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ Nonempty (Deformation A U W M) := by
  obtain ⟨V,ho,hv,⟨H⟩⟩ := h
  let B := (Prod.snd '' (H.H ⁻¹' Wᶜ))ᶜ
  have hb : IsOpen B := (isClosedMap_snd_of_compactSpace _ (hw.isClosed_compl.preimage H.H.continuous)).isOpen_compl
  have hk (z : V) : z ∈ B ↔ ∀ i, H.H (i,z) ∈ W := by
    constructor
    · exact fun h i => by_contra fun e => h ⟨(i,z),e,rfl⟩
    rintro h ⟨⟨i,y⟩,hy,rfl⟩
    exact hy (h i)
  let U := Subtype.val '' B
  let g (x : U) : V := x.2.choose
  have hg (x : U) : (g x).val = x.val := x.2.choose_spec.2
  have hc : Continuous g := IsInducing.subtypeVal.continuous_iff.mpr (continuous_subtype_val.congr fun x => (hg x).symm)
  refine ⟨U,ho.isOpenMap_subtype_val _ hb,fun x hx => ⟨⟨x,hv hx⟩,(hk _).mpr (fun i => he (H.relative i _ hx)),rfl⟩,
    ⟨⟨⟨⟨fun z => H.H (z.1,g z.2),H.H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩,
      fun z => (H.start _).trans (hg z),fun z => H.finish _,fun i z => (hk _).mp z.2.choose_spec.1 i,
      fun i x hx => H.relative i _ ((hg x).symm ▸ hx)⟩,fun i x hx => H.marked i _ ((hg x).symm ▸ hx)⟩⟩⟩

theorem Deforms.map {B N : Set Y} {f : X → Y} (h : Deforms A M) (hf : IsOpenEmbedding f)
    (hb : B ⊆ range f) (he : ∀ x, x ∈ A ↔ f x ∈ B) (hn : ∀ x, x ∈ M ↔ f x ∈ N) : Deforms B N := by
  obtain ⟨U,ho,hu,⟨H⟩⟩ := h
  let V := f '' U
  let g (x : V) : U := ⟨x.2.choose,x.2.choose_spec.1⟩
  have hg (x : V) : f (g x).val = x.val := x.2.choose_spec.2
  have hc : Continuous g := IsInducing.subtypeVal.continuous_iff.mpr
    (hf.isEmbedding.continuous_iff.mpr (continuous_subtype_val.congr fun x => (hg x).symm))
  refine ⟨V,hf.isOpenMap _ ho,?_,⟨?_⟩⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := hb hy
    exact ⟨x,hu ((he x).mpr hy),rfl⟩
  exact { H := ⟨fun z => f (H.H (z.1,g z.2)),
            hf.continuous.comp (H.H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd)))⟩
          start := fun x => (congrArg f (H.start _)).trans (hg x)
          finish := fun x => (he _).mp (H.finish _)
          within := fun _ _ => mem_univ _
          relative := fun i x hx => (he _).mp (H.relative i _ ((he _).mpr ((hg x).symm ▸ hx)))
          marked := fun i x hx => (hn _).mp (H.marked i _ ((hn _).mpr ((hg x).symm ▸ hx))) }

theorem Deforms.homeo {B N : Set Y} (h : Deforms A M) (e : X ≃ₜ Y) (he : ∀ x, x ∈ A ↔ e x ∈ B) (hn : ∀ x, x ∈ M ↔ e x ∈ N) : Deforms B N :=
  h.map e.isOpenEmbedding (fun y _ => e.surjective y) he hn

end Marked

end SharpPeriods.RelativeBetti.BaseChange
