module

public import PeriodBoundaryCover.Trace

@[expose] public section

/-!
# Finite complex coverings and unweighted traces
-/

namespace SharpPeriods.BoundaryCover

open Set Function Filter Topology CategoryTheory AlgebraicGeometry AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## A proper étale map over an arbitrary smooth base
-/

section d37proper

open scoped Classical Schemes AlgebraicGeometry AffineRings
open Schemes (origin Point Character along)
open RationalEtale (coords)
variable {X Y:Schemes.Space}{M:X.left.Modules}{N:Y.left.Modules}


theorem at_base {R S U V:Type}[TopologicalSpace R][TopologicalSpace S]
    [TopologicalSpace U][TopologicalSpace V] {g:R→S}{i:U→R}{j:V→S}{p:U→V}
    (hi:IsOpenEmbedding i)(hj:IsOpenEmbedding j) (eqn:∀x,g (i x)=j (p x))
    (he:range i=g ⁻¹' range j) (h:Covering p)(y:V):
    (Fiber g (j y)).Finite ∧ IsEvenlyCovered g (j y) (Fiber g (j y)):=by
  let e:=hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he)
  have a:IsEvenlyCovered (j ∘ p) (j y) (Fiber p y):=
    IsEvenlyCovered.subtypeVal_comp _ hj.isOpen_range
      ((h.covering y).homeomorph_comp hj.isEmbedding.toHomeomorph)
  have b: (j ∘ p) ∘ e.symm = fun x:(g ⁻¹' range j)=>g x.val:=by
    funext x
    exact (eqn (e.symm x)).symm.trans (congrArg (fun z:(g ⁻¹' range j)=>g z.val) (e.apply_symm_apply x))
  have c:=a.comp_homeomorph e.symm
  rw [b] at c
  have d:=IsEvenlyCovered.comp_subtypeVal (range j) hj.isOpen_range
    (he ▸ hi.isOpen_range) (mem_range_self y) c
  let _:=enumeration h.finite y
  let _:=Finite.of_equiv _ d.fiberHomeomorph.toEquiv
  exact ⟨Set.toFinite _,d.to_isEvenlyCovered_preimage⟩

variable [Smooth Y.hom](f:X⟶Y)[AlgebraicGeometry.Etale f.left][IsProper f.left]
theorem properCover : Covering (along f):=by
  have step (U:Op Y)(u:Point (Schemes.affine ((Op.chart U).ring))):
      (Fiber (along f) (along (Op.chart U).enter u)).Finite ∧
      IsEvenlyCovered (along f) (along (Op.chart U).enter u)
        (Fiber (along f) (along (Op.chart U).enter u)):=by
    let j:=(Op.chart U).enter
    have : Smooth (Schemes.affine ((Op.chart U).ring)).hom:=by rw [←j.w];infer_instance
    have : AlgebraicGeometry.Etale (Schemes.pr₂ f j).left:=by
      change AlgebraicGeometry.Etale (Limits.pullback.snd f.left j.left)
      infer_instance
    have : IsProper (Schemes.pr₂ f j).left:=by
      change IsProper (Limits.pullback.snd f.left j.left)
      infer_instance
    have : CompactSpace (Schemes.pull f j).left:=QuasiCompact.compactSpace_of_compactSpace (Schemes.pr₂ f j).left
    have : Smooth (Schemes.pull f j).hom:=by rw [←(Schemes.pr₂ f j).w];infer_instance
    have : IsSeparated (Schemes.pull f j).hom:=by rw [←(Schemes.pr₂ f j).w];infer_instance
    exact at_base (Schemes.along_embedding _) (Schemes.along_embedding j)
      (Schemes.square_apply f j) (Schemes.pull_range f j) (finiteCover (Schemes.pr₂ f j)) u
  have allY (y:Point Y) : (Fiber (along f) y).Finite ∧ IsEvenlyCovered (along f) y (Fiber (along f) y):=by
    obtain ⟨U',hU',hU,_⟩:=exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (origin y))
    let U:Op Y:=⟨U',hU'⟩
    rw [←Op.point_char U hU]
    exact step U _
  exact ⟨fun y=>(allY y).1,fun y=>(allY y).2⟩

end d37proper

/-!
## Finite complex coverings and unweighted traces
-/

section d37summary

open scoped Classical Schemes AlgebraicGeometry AffineRings
open Schemes (origin Point Character along)
open RationalEtale (coords)
variable {X Y:Schemes.Space}{M:X.left.Modules}{N:Y.left.Modules}


structure Claims : Prop where
  localMap : ∀{X Y:Schemes.Space}[Smooth Y.hom](f:X⟶Y)[AlgebraicGeometry.Etale f.left],
    IsLocalHomeomorph (along f)
  properMap : ∀{X Y:Schemes.Space}[Smooth Y.hom](f:X⟶Y)[AlgebraicGeometry.Etale f.left][IsProper f.left],
    Covering (along f)
  sum : ∀{R S V:Type}[TopologicalSpace R][TopologicalSpace S][AddCommMonoid V]{g:R→S}
    (h:Covering g)(a:R→V)(y:S), (∀x,g x=y → ∀ᶠt in 𝓝 x,a t=a x) →
    ∀ᶠz in 𝓝 y,trace h.finite a z=trace h.finite a y

theorem verified : Claims where
  localMap := by
    intro X Y _ f _
    have : Smooth X.hom:=by rw [←f.w];infer_instance
    exact local_homeo f
  properMap := @properCover
  sum := fun h a y e => locally h a y e

end d37summary

end
end SharpPeriods.BoundaryCover
