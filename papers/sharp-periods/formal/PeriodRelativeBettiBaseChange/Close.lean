module

public import PeriodRelativeBettiBaseChange.Relative
public import PeriodRelativeBettiBaseChange.Rejoin

@[expose] public section

/-!
# Closed maps give actual specialization isomorphisms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact
open Schemes Set Cycles.Transport unitInterval
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Space} [LocallyOfFiniteType S.hom] (A : Position S) (x : Point S)

def Cofinal := ∀ (W : Set (Point A.X)), IsOpen W → {y | along A.p y = x} ⊆ W →
  ∃ V : Opens (Point S), x ∈ V ∧ along A.p ⁻¹' V ⊆ W

omit [LocallyOfFiniteType S.hom] in
theorem cofinal (h : IsClosedMap (along A.p)) : Cofinal A x := by
  intro W hw he
  refine ⟨⟨_,(h _ hw.isClosed_compl).isOpen_compl⟩,fun ⟨y,hy,hh⟩ => hy (he hh),?_⟩
  exact fun y hy => by_contra fun z => hy ⟨y,z,rfl⟩

theorem deform (hc : Cofinal A x) (hd : Marked.Deforms {y | along A.p y = x} (range (along A.i))) :
    Good A x := by
  apply Rejoins.good
  apply rejoins
  intro U hx
  obtain ⟨W,hw,hm,⟨H⟩⟩ := hd.shrink (U.isOpen.preimage ((Image.map A.p).hom.continuous))
    (fun _ hy => show along A.p _ ∈ U from hy.symm ▸ hx)
  obtain ⟨V,hv,hW⟩ := hc W hw hm
  let O := V ⊓ U
  have ho : x ∈ O := ⟨hv,hx⟩
  have hj : O ≤ U := inf_le_right
  let F := A.space
  let a : F.bundle.total O → W := fun z => ⟨z.val.2,hW (show along A.p z.val.2 ∈ V from (show along A.p z.val.2 = z.val.1 from z.2.2).symm ▸ z.2.1.1)⟩
  have ha : Continuous a := continuous_subtype_val.snd.subtype_mk _
  let r : C(F.bundle.total O, F.bundle.locus x) :=
    ⟨fun y => ⟨H.H (1,a y),H.finish _⟩,(H.H.continuous.comp (continuous_const.prodMk ha)).subtype_mk _⟩
  let g : F.tube O ⟶ F.bundle.fiber x := ofMap r (fun _ hy => H.marked 1 _ hy)
  refine ⟨O,ho,hj,g,?_,?_⟩
  · let b : F.bundle.locus x → W := fun z => ⟨z.val,hm z.2⟩
    have hb : Continuous b := continuous_subtype_val.subtype_mk _
    let K : C(I × F.bundle.locus x, F.bundle.locus x) :=
      ⟨fun z => ⟨H.H (z.1,b z.2),H.relative _ _ z.2.2⟩,
        (H.H.continuous.comp (continuous_fst.prodMk (hb.comp continuous_snd))).subtype_mk _⟩
    symm
    exact relative_homotopy A.k K (fun t y hy => H.marked t (b y) hy) _ _
      (fun y => Subtype.ext (H.start (b y))) (fun _ => rfl)
  let u (z : I × F.bundle.total O) := H.H (z.1,a z.2)
  have hu : Continuous u := H.H.continuous.comp (continuous_fst.prodMk (ha.comp continuous_snd))
  let K : C(I × F.bundle.total O,F.bundle.total U) :=
    ⟨fun z => ⟨(along A.p (u z),u z),H.within _ _,rfl⟩,
      ((((Image.map A.p).hom.continuous).comp hu).prodMk hu).subtype_mk _⟩
  symm
  refine relative_homotopy A.k K (fun t y hy => H.marked t (a y) hy) _ _ ?_ ?_
  · intro y
    exact Subtype.ext (Prod.ext ((congrArg (along A.p) (H.start (a y))).trans y.2.2) (H.start (a y)))
  exact fun y => Subtype.ext (Prod.ext (H.finish (a y)) rfl)

theorem closed [T2Space (Point A.X)] (h : IsClosedMap (along A.p)) : Good A x :=
  deform A x (cofinal A x h) (Marked.scheme A.p A.i x)

end SharpPeriods.RelativeBetti.BaseChange
