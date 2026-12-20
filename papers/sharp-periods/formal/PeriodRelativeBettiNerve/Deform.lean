module

public import Mathlib.Topology.Maps.Proper.Basic

public import PeriodCycles.Retraction

@[expose] public section

/-!
# Relative deformations of open neighborhoods
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Deformation (A U W : Set X) where
  H : C(I × U,X)
  start : ∀ x, H (0,x) = x.val
  finish : ∀ x, H (1,x) ∈ A
  within : ∀ t x, H (t,x) ∈ W
  relative : ∀ t x, x.val ∈ A → H (t,x) ∈ A

def Deforms (A : Set X) := ∃ U, IsOpen U ∧ A ⊆ U ∧ Nonempty (Deformation A U univ)

variable {A U W : Set X}

theorem Deformation.subset (H : Deformation A U W) : U ⊆ W := fun x h =>
  (congrArg (· ∈ W) (H.start ⟨x,h⟩)).mp (H.within 0 ⟨x,h⟩)

theorem Deforms.shrink (h : Deforms A) (hw : IsOpen W) (he : A ⊆ W) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ Nonempty (Deformation A U W) := by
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
    ⟨⟨⟨fun z => H.H (z.1,g z.2),H.H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩,
      fun z => (H.start _).trans (hg z),fun z => H.finish _,fun i z => (hk _).mp z.2.choose_spec.1 i,
      fun i x hx => H.relative i _ ((hg x).symm ▸ hx)⟩⟩⟩

theorem Deforms.map {B : Set Y} {f : X → Y} (h : Deforms A) (hf : IsOpenEmbedding f)
    (hb : B ⊆ range f) (he : ∀ x, x ∈ A ↔ f x ∈ B) : Deforms B := by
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
          relative := fun i x hx => (he _).mp (H.relative i _ ((he _).mpr ((hg x).symm ▸ hx))) }

theorem Deforms.homeo {B : Set Y} (h : Deforms A) (e : X ≃ₜ Y) (he : ∀ x, x ∈ A ↔ e x ∈ B) : Deforms B :=
  h.map e.isOpenEmbedding (fun y _ => e.surjective y) he

end SharpPeriods.Hyperdescent
