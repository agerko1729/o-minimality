module

public import PeriodRelativeBettiBaseChange.Transfer

@[expose] public section

/-!
# Detecting base change along an open embedding without assuming local triviality
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Topology
open Rational (ModQ Psh)

namespace Transfer

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {P : Psh Y} {R : Psh X} (h : P ⟶ (out f).obj R)
  (hf : IsOpenEmbedding f) (hi : ∀ U : Opens Y, ↑U ⊆ range f → IsIso (h.app (op U))) (x : X)

include hf in
theorem opens (V : Opens X) (hv : x ∈ V) : ∃ (U : Opens Y), f x ∈ U ∧ (↑U : Set Y) = f '' (V : Set X) ∧
    (Opens.map f).obj U = V :=
  ⟨⟨f '' (V : Set X),hf.isOpenMap _ V.isOpen⟩,⟨x,hv,rfl⟩,rfl,SetLike.ext' (preimage_image_eq _ hf.injective)⟩

include hf hi in
theorem open_iso : IsIso (germ f h x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨U,hu,v,rfl⟩ := P.exists_germ_eq z
    let W := (Opens.map f).obj U
    let a : R.obj (op W) := h.app (op U) v
    have he : R.germ W x hu a = R.germ W x hu 0 := (evaluate f h x U hu v).symm.trans (hz.trans (map_zero _).symm)
    obtain ⟨V,hv,j,_,hj⟩ := R.germ_eq x hu hu a 0 he
    obtain ⟨B,hb,eq,rfl⟩ := opens f hf x V hv
    have hBU : B ≤ U := by
      intro y hy
      have hh : y ∈ f '' ↑((Opens.map f).obj B) := eq ▸ hy
      obtain ⟨q,hq,rfl⟩ := hh
      exact leOfHom j hq
    let r := homOfLE hBU
    have h0 : P.map r.op v = 0 := by
      apply ((ConcreteCategory.isIso_iff_bijective _).mp (hi B (eq.subset.trans (image_subset_range _ _)))).1
      have hm := ConcreteCategory.congr_hom (h.naturality r.op) v
      exact hm.trans (hj.trans ((map_zero _).trans (map_zero _).symm))
    rw [← P.germ_res_apply r _ hb v,h0,map_zero]
    rfl
  intro z
  obtain ⟨V,hv,v,rfl⟩ := R.exists_germ_eq z
  obtain ⟨U,hu,eq,rfl⟩ := opens f hf x V hv
  obtain ⟨a,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hi U (eq.subset.trans (image_subset_range _ _)))).2 v
  exact ⟨P.germ U (f x) hu a,evaluate f h x U hu a⟩

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
