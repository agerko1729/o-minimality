module

public import PeriodRelativeBettiBaseChange.Site
public import PeriodRelativeBettiBaseChange.OpenMap

@[expose] public section

/-!
# Open base change for the rational higher direct images of any finite-type pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact Schemes Set Topology
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Position S) (u : T ⟶ S)

section
variable (h : IsEmbedding (along u)) (U : Opens (Point S)) (hr : ↑U ⊆ range (along u))

def tubeHomeo : (target A u).space.bundle.total (inverse u U) ≃ₜ A.space.bundle.total U := by
  let L := geometric A.p A.i u
  let B := (target A u).space.bundle
  let D := A.space.bundle
  let V := inverse u U
  let inv : D.total U → Point T := fun z => h.toHomeomorph.symm ⟨z.val.1,hr z.2.1⟩
  have hi (z : D.total U) : along u (inv z) = z.val.1 := congrArg Subtype.val (h.toHomeomorph.apply_symm_apply _)
  have hc : Continuous inv := h.toHomeomorph.symm.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  let model : D.total U → {z : Point T × Point A.X // z.2 ∈ D.locus (along u z.1)} :=
    fun z => ⟨(inv z,z.val.2),by rw [hi];exact z.2.2⟩
  have hm : Continuous model := (hc.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  let g : D.total U → B.total V := fun z => ⟨(inv z,L.lift (model z)),(congrArg (fun x => x ∈ U) (hi z)).mpr z.2.1,L.into _⟩
  let f : B.total V → D.total U := (tube A u U).hom.right
  refine { toFun := f, invFun := g, continuous_toFun := (tube A u U).hom.right.hom.continuous,
           continuous_invFun := (hc.prodMk (L.lift.continuous.comp hm)).subtype_mk _,
           right_inv := fun z => Subtype.ext (Prod.ext (hi z) (L.after (model z))), left_inv := fun z => ?_ }
  have hk : inv (f z) = z.val.1 := h.injective (hi _)
  refine Subtype.ext (Prod.ext hk ?_)
  exact L.unique _ (hk ▸ (g (f z)).2.2) z.2.2 (L.after (model (f z)))

include h hr in
theorem tube_iso : IsIso (tube A u U) := by
  let e : (target A u).space.tube (inverse u U) ≅ A.space.tube U := Cycles.Transport.ofHomeomorph (tubeHomeo A u h U hr)
    (fun x => (geometric A.p A.i u).relative _ _ x.2.2)
  have eq : tube A u U = e.hom := Cycles.Transport.pair_ext rfl
  rw [eq]
  infer_instance

end

theorem open_iso (h : IsOpenEmbedding (along u)) (x : Point T) : IsIso (change A u x) := by
  refine Transfer.open_iso (Image.map u) (classify A u) h (fun U hu => ?_) x
  let _ := tube_iso A u h.isEmbedding U hu
  change IsIso ((contra A.k).map (tube A u U).op)
  infer_instance

theorem open_good_iff (h : IsOpenEmbedding (along u)) (x : Point T) :
    Good A (along u x) ↔ Good (target A u) x := by
  rw [iff_before,iff_before]
  let _ := open_iso A u h x
  have he := compatible_fiber A u x
  constructor
  · intro ha
    exact IsIso.of_isIso_fac_left (hh := show IsIso (read A _ ≫ (groups A u x).hom) from inferInstance) he
  · intro hb
    exact IsIso.of_isIso_fac_right (hh := show IsIso (change A u x ≫ read _ x) from inferInstance) he.symm

end SharpPeriods.RelativeBetti.BaseChange
