module

public import PeriodRelativeBettiLocalSystem.Window
public import Mathlib.Topology.LocallyConstant.Algebra

@[expose] public section

/-!
# Locally constant coordinates for flat fields
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter
open scoped Classical Topology

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  {U W : Opens S} {M : Type} (g : M → flat F k U) (hW : W ≤ U)

theorem coordinates_local (ht : (F.rule k).System) (hi : ∀ x ∈ U, Function.Injective (fun t => (g t).val x))
    (s : flat F k W) (f : W → M) (he : ∀ y, (g (f y)).val y.val = s.val y.val)
    (hw : W ≤ U) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have hh := ht.unique ((g (f x)).2.1 _ (hw x.2)) (s.2.1 _ x.2) (he x)
  filter_upwards [(continuous_subtype_val.tendsto x).eventually hh] with y hy
  exact hi y.val (hw y.2) ((he y).trans hy.symm)

def paste (t : LocallyConstant W M) (x : S) : F.V k x :=
  if hx : x ∈ W then (g (t ⟨x,hx⟩)).val x else 0

theorem paste_value (t : LocallyConstant W M) (x : S) (hx : x ∈ W) :
    paste F k g t x = (g (t ⟨x,hx⟩)).val x := dite_eq_left hx

include hW in
theorem paste_flat (t : LocallyConstant W M) : paste F k g t ∈ flat F k W := by
  constructor
  · intro x hx
    let a : W := ⟨x,hx⟩
    obtain ⟨O,ho,ha,ht⟩ := t.isLocallyConstant.exists_open a
    apply (F.rule k).congr ((g (t a)).2.1 _ (hW hx))
    filter_upwards [(W.2.isOpenMap_subtype_val O ho).mem_nhds (mem_image_of_mem _ ha)] with y hy
    obtain ⟨v,hv,rfl⟩ := hy
    rw [paste_value _ _ _ _ _ v.2]
    exact congrArg (fun j => (g j).val v.val) (ht v hv).symm
  · intro x hx
    exact dite_eq_right hx

variable (h : AllPoints F U) (ht : (F.rule k).System)

def readAt (s : sections F k W) (x : W) : cohom ℚ (F.tube U) k :=
  (coordinate F k h x (hW x.2)).symm (value F k x.2 s)

theorem read_value (s : sections F k W) (x : W) :
    (onOpen k F U (readAt F k hW h s x)).val.val x.val = s.val.val x.val :=
  congrArg Subtype.val ((coordinate F k h x (hW x.2)).apply_symm_apply (value F k x.2 s))

def readSection (s : sections F k W) : LocallyConstant W (cohom ℚ (F.tube U) k) :=
  ⟨readAt F k hW h s, coordinates_local F k (fun t => (onOpen k F U t).val) ht
    (fun x hx _ _ e => (coordinate F k h x hx).injective (Subtype.ext e))
    s.val _ (read_value F k hW h s) hW⟩

def showSection (t : LocallyConstant W (cohom ℚ (F.tube U) k)) : sections F k W := by
  let v := fun a => (onOpen k F U a).val
  refine ⟨⟨paste F k v t,paste_flat F k v hW t⟩,fun x hx => ?_⟩
  change paste F k v t x ∈ values F k x
  rw [paste_value _ _ _ _ _ hx]
  exact (onOpen k F U (t ⟨x,hx⟩)).2 x (hW hx)

theorem show_value (t : LocallyConstant W (cohom ℚ (F.tube U) k)) (x : W) :
    (showSection F k hW t).val.val x.val = (onOpen k F U (t x)).val.val x.val :=
  paste_value F k (fun a => (onOpen k F U a).val) t x.val x.2

/-- On each subopen the sections are exactly locally constant
functions with values in the same vector space. -/
def trivialize : sections F k W ≃ₗ[ℚ] LocallyConstant W (cohom ℚ (F.tube U) k) where
  toFun := readSection F k hW h ht
  invFun := showSection F k hW
  left_inv s := Subtype.ext ((F.rule k).ext (fun x hx =>
    (show_value _ _ _ _ ⟨x,hx⟩).trans (read_value F k hW h s ⟨x,hx⟩)))
  right_inv t := LocallyConstant.ext fun x => (coordinate F k h x (hW x.2)).injective
    (Subtype.ext ((read_value F k hW h _ x).trans (show_value F k hW t x)))
  map_add' a b := LocallyConstant.ext fun x =>
    map_add ((coordinate F k h x (hW x.2)).symm.toLinearMap.comp (value F k x.2)) a b
  map_smul' c a := LocallyConstant.ext fun x =>
    map_smul ((coordinate F k h x (hW x.2)).symm.toLinearMap.comp (value F k x.2)) c a

theorem trivialize_res {V : Opens S} (hv : V ≤ W) (s : sections F k W) (x : V) :
    trivialize F k (hv.trans hW) h ht (res F k hv s) x =
      trivialize F k hW h ht s ⟨x.val,hv x.2⟩ :=
  congrArg (coordinate F k h x (hW (hv x.2))).symm (res_value F k hv x.2 s)

end SharpPeriods.RelativeBetti.LocalSystem
