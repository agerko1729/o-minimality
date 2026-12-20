module

public import PeriodBoundaryCover.Points
public import PeriodDeligneModification

@[expose] public section

/-!
# Summing locally constant values over the geometric fibers
-/

namespace SharpPeriods.BoundaryCover

open Set Function Filter Topology CategoryTheory AlgebraicGeometry AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## A finite étale morphism gives a finite covering of complex points
-/

section d37finite

open scoped Classical
variable {R S:Type}[TopologicalSpace R][TopologicalSpace S](g:R→S)

abbrev Fiber (y:S):=g ⁻¹' {y}
def FiniteFibers:=∀y,(Fiber g y).Finite
structure Covering : Prop where
  finite : FiniteFibers g
  covering : IsCoveringMap g

theorem covered [T2Space R] (h:IsProperMap g)(e:IsLocalHomeomorph g):Covering g:=by
  have a (y:S) : ∀x∈Fiber g y,∃φ:OpenPartialHomeomorph R S,x∈φ.source ∧ φ=g:=by
    intro x _
    obtain ⟨t,ht,he⟩:=e x
    exact ⟨t,ht,he.symm⟩
  have b:FiniteFibers g:=fun y=>(h.isCompact_preimage isCompact_singleton).finite
    (IsDiscrete.of_openPartialHomeomorph g subset_rfl (a y))
  exact ⟨b,fun y=>h.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph (b y) (a y)⟩

open scoped Classical Schemes AlgebraicGeometry AffineRings
open Schemes (origin Point Character along)
open RationalEtale (coords)
variable {X Y:Schemes.Space}{M:X.left.Modules}{N:Y.left.Modules}

variable [Smooth X.hom][Smooth Y.hom](f:X⟶Y)[AlgebraicGeometry.Etale f.left]
theorem finiteCover [CompactSpace X.left][IsSeparated X.hom][UniversallyClosed f.left] :
    Covering (along f):=by
  let _:=DeligneModification.hausdorff X
  exact covered _ (RelativeBetti.BaseChange.Ultra.proper f) (local_homeo f)

end d37finite

/-!
## Summing locally constant values over the geometric fibers
-/

section d37trace

open scoped Classical
variable {R S:Type}[TopologicalSpace R][TopologicalSpace S](g:R→S)

variable {V:Type}[AddCommMonoid V]{g}
abbrev enumeration (h:FiniteFibers g)(y:S):Fintype (Fiber g y):=(h y).fintype
def trace (h:FiniteFibers g)(a:R→V)(y:S):V:=
  letI:=enumeration h y
  ∑i:Fiber g y,a i
variable (h:Covering g)(a:R→V)(y:S)
theorem locally (p:∀x,g x=y → ∀ᶠt in 𝓝 x,a t=a x):
    ∀ᶠz in 𝓝 y,trace h.finite a z=trace h.finite a y:=by
  obtain ⟨_,U,hU,ho,_,H,hH⟩:=h.covering y
  let I:=Fiber g y
  let _:=enumeration h.finite y
  have eqn (z:U)(i:I): g (H.symm (z,i)).val=z.val := by
    rw [←hH,H.apply_symm_apply]
  let e (z:U): I≃Fiber g z.val :=
    {toFun i:=⟨(H.symm (z,i)).val,eqn z i⟩
     invFun w:=(H ⟨w.val,show g w.val∈U from (show g w.val=z.val from w.prop).symm ▸ z.prop⟩).2
     left_inv i:=congrArg Prod.snd (H.apply_symm_apply (z,i))
     right_inv w:=by
       apply Subtype.ext
       let p:g ⁻¹' U:=⟨w.val,show g w.val∈U from (show g w.val=z.val from w.prop).symm ▸ z.prop⟩
       have he:(H p).1=z:=Subtype.ext ((hH p).trans w.prop)
       change (H.symm (z,(H p).2)).val=p.val
       exact congrArg Subtype.val ((congrArg H.symm (show (z,(H p).2)=H p from Prod.ext he.symm rfl)).trans (H.symm_apply_apply p))}
  have ht (z:U): (∑i:I,a (H.symm (z,i)).val)=trace h.finite a z.val:=by
    let _:=enumeration h.finite z.val
    exact (e z).sum_comp (fun w=>a w.val)
  let z₀:U:=⟨y,hU⟩
  have hb:∀ᶠz in 𝓝 z₀,∀i:I,a (H.symm (z,i)).val=a (H.symm (z₀,i)).val:=by
    apply Filter.eventually_all.mpr
    intro i
    have hc:Continuous (fun z:U=>(H.symm (z,i)).val):=by fun_prop
    exact hc.continuousAt.eventually (p _ (eqn z₀ i))
  have hc:∀ᶠz in 𝓝 z₀, trace h.finite a z.val=trace h.finite a y:=by
    filter_upwards [hb] with z hz
    exact (ht z).symm.trans ((Finset.sum_congr rfl (fun i _=>hz i)).trans (ht z₀))
  exact mem_of_superset (ho.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hc)
    (fun _ ⟨_,hv,he⟩=>he ▸ hv)

end d37trace

end
end SharpPeriods.BoundaryCover
