module

public import PeriodRelativeBettiImage.Germs
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

/-!
# A countable shrinking of a cover by local representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopCat.Presheaf TopologicalSpace Opposite Filter
open scoped Topology

variable {X : TopCat.{0}} {F : Psh X} {U : Opens X} (a : sectionAt (germs F) U)

structure Patch where
  V : Opens X
  W : Opens X
  smaller : W ≤ V
  closed : closure (W : Set X) ∩ U ⊆ V
  le : V ≤ U
  b : sectionAt F V
  eqn : toLocal F V b = cut (germs F) le a

namespace Patch

variable {a}

theorem germ (p : Patch a) {x : X} (h : x ∈ p.V) :
    (germs F).germ p.V x h (toLocal F p.V p.b) = (germs F).germ U x (p.le h) a := by
  rw [p.eqn]
  exact (germs F).germ_res_apply (homOfLE p.le) _ _ _

theorem match_at (p q : Patch a) {x : X} (hp : x ∈ p.V) (hq : x ∈ q.V) :
    ∃ T : Opens X, ∃ _ : x ∈ T, ∃ i : T ≤ p.V, ∃ j : T ≤ q.V, cut F i p.b = cut F j q.b := by
  have he := (same F p.b q.b).mp ((p.germ hp).trans (q.germ hq).symm)
  obtain ⟨T,ht,i,j,eq⟩ := F.germ_eq x hp hq _ _ he
  exact ⟨T,ht,leOfHom i,leOfHom j,eq⟩

end Patch

variable [RegularSpace U]

theorem patch_at {x : X} (hx : x ∈ U) : ∃ p : Patch a, x ∈ p.W := by
  obtain ⟨V,hV,h,b,he⟩ := local_rep F a hx
  let c : U := ⟨x,hx⟩
  let f : U → X := Subtype.val
  have hn : f ⁻¹' (V : Set X) ∈ 𝓝 c := (V.2.preimage continuous_subtype_val).mem_nhds hV
  obtain ⟨t,ht,hc,hs⟩ := exists_mem_nhds_isClosed_subset hn
  obtain ⟨w,hw,ho,hxw⟩ := mem_nhds_iff.mp ht
  obtain ⟨s,hS,eq⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hc
  have hh : closure (f '' w) ⊆ s := closure_minimal (by
    rintro _ ⟨y,hy,rfl⟩
    exact (Set.ext_iff.mp eq y).mpr (hw hy)) hS
  let W : Opens X := ⟨f '' w,U.2.isOpenMap_subtype_val _ ho⟩
  have hW : W ≤ V := image_subset_iff.mpr (hw.trans hs)
  exact ⟨⟨V,W,hW,fun y hy => hs ((Set.ext_iff.mp eq ⟨y,hy.2⟩).mp (hh hy.1)),h,b,he⟩,c,hxw,rfl⟩

theorem patches (hl : IsLindelof (U : Set X)) (hu : (U : Set X).Nonempty) :
    ∃ p : ℕ → Patch a, ∀ x ∈ U, ∃ i, x ∈ (p i).W := by
  let O : Patch a → Set X := fun p => p.W
  have hc : (U : Set X) ⊆ ⋃ p, O p := fun _ hx => mem_iUnion.mpr (patch_at a hx)
  obtain ⟨s,hs,ht⟩ := hl.elim_countable_subcover
    O (fun p => p.W.2) hc
  obtain ⟨x,hx⟩ := hu
  obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp (ht hx)
  obtain ⟨f,hf⟩ := hs.exists_surjective ⟨p,hp⟩
  refine ⟨fun i => (f i).val,fun y hy => ?_⟩
  obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp (ht hy)
  obtain ⟨j,hj⟩ := hf ⟨q,hq⟩
  exact ⟨j,by change y ∈ O (f j).val; rw [hj]; exact hyq⟩

end SharpPeriods.RelativeBetti.Image
