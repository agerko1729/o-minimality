module

public import PeriodRelativeBetti.Tubes
public import PeriodRelativeBetti.Contraction

@[expose] public section

/-!
# Comparison of a fiber with the relative pair over a contractible neighborhood
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport TopologicalSpace unitInterval

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)
  {x : S} {U W : Set S} (P : Product F.bundle W) (h : U ⊆ W)

def view : C(F.bundle.total U,P.Model) :=
  P.projection.comp ⟨fun z => ⟨z.val,h z.2.1,z.2.2⟩,continuous_subtype_val.subtype_mk _⟩

def read : F.tube U ⟶ P.model :=
  ofMap (F.view P h) (fun z hz => P.projection_relative ⟨z.val,h z.2.1,z.2.2⟩ hz)

theorem ins_read (hx : x ∈ U) : F.ins hx ≫ F.read P h = (P.pairIso x (h hx)).inv := by
  apply pair_ext
  ext y
  exact P.inverse x _ y

def run (x : W) (y : P.Model) : X := (P.iso x.val x.property y).val

variable (K : Contraction x U) (hP : P.Joint)

def slider : C(I × F.bundle.total U,↥W) :=
  ⟨fun z => ⟨K.path (z.1,⟨z.2.val.1,z.2.2.1⟩),h (K.within _ _)⟩,by fun_prop⟩

def slide : C(I × F.bundle.total U,F.bundle.total U) :=
  ⟨fun z => ⟨((F.slider h K z).val,F.run P (F.slider h K z) (F.view P h z.2)),K.within _ _,(P.iso _ _ _).2⟩,
    ((continuous_subtype_val.comp (F.slider h K).continuous).prodMk
      (hP.comp ((F.slider h K).continuous.prodMk ((F.view P h).continuous.comp continuous_snd)))).subtype_mk _⟩

theorem slide_start (hx : x ∈ U) (z : F.bundle.total U) :
    F.slide P h K hP (0,z) = (F.read P h ≫ (P.pairIso x (h hx)).hom ≫ F.ins hx).hom.right z := by
  have he : F.slider h K (0,z) = ⟨x,h hx⟩ := Subtype.ext (K.start _)
  apply Subtype.ext
  change ((F.slider h K (0,z)).val,F.run P (F.slider h K (0,z)) (F.view P h z)) = _
  rw [he]
  rfl

theorem slide_end (z : F.bundle.total U) : F.slide P h K hP (1,z) = z := by
  have he : F.slider h K (1,z) = ⟨z.val.1,h z.2.1⟩ := Subtype.ext (K.finish _)
  apply Subtype.ext
  change ((F.slider h K (1,z)).val,F.run P (F.slider h K (1,z)) (F.view P h z)) = z.val
  rw [he]
  have hv : F.view P h z = (P.iso _ (h z.2.1)).symm ⟨z.val.2,z.2.2⟩ :=
    P.inverse _ (h z.2.1) ⟨z.val.2,z.2.2⟩
  rw [hv,run,Homeomorph.apply_symm_apply]

theorem slide_relative (i : I) (z : F.bundle.total U) (hz : z ∈ F.part U) :
    F.slide P h K hP (i,z) ∈ F.part U :=
  (P.preserves _ _ _).mp (P.projection_relative ⟨z.val,h z.2.1,z.2.2⟩ hz)

include P h K hP in
theorem insert_iso (hx : x ∈ U) (k : ℕ) : IsIso ((singular k).map (F.insert hx)) := by
  have he := relative_homotopy k (F.slide P h K hP) (F.slide_relative P h K hP)
    (F.read P h ≫ (P.pairIso x (h hx)).hom ≫ F.ins hx) (𝟙 _) (F.slide_start P h K hP hx) (F.slide_end P h K hP)
  have ht : IsIso ((singular k).map (F.ins hx)) := by
    refine ⟨⟨(singular k).map (F.read P h ≫ (P.pairIso x (h hx)).hom),?_,?_⟩⟩
    · rw [← Functor.map_comp,← Category.assoc,F.ins_read,Iso.inv_hom_id,CategoryTheory.Functor.map_id]
    · rw [← Functor.map_comp,Category.assoc,he,CategoryTheory.Functor.map_id]
  rw [insert,Functor.map_comp]
  infer_instance

/-- Restriction to the fiber is an isomorphism on a basis of
open neighborhoods, simultaneously in all degrees. -/
theorem basis (hB : F.Trivializes) (hS : Contracts S) (x : S) (A : Set S) (hA : A ∈ 𝓝 x) :
    ∃ (U : Opens S) (hx : x ∈ U), (U : Set S) ⊆ A ∧ ∀ k, Function.Bijective (pull k (F.insert hx)) := by
  obtain ⟨W,P,hW,hP⟩ := hB x
  obtain ⟨U,ho,hx,h,⟨K⟩⟩ := hS x _ (inter_mem hW hA)
  refine ⟨⟨U,ho⟩,hx,fun _ hu => (h hu).2,fun k => ?_⟩
  let _ := F.insert_iso P (h.trans inter_subset_left) K hP hx k
  exact (asIso ((singular k).map (F.insert hx))).toLinearEquiv.dualMap.bijective

end Family

end SharpPeriods.RelativeBetti
