module

public import PeriodPureProjection.Direction

@[expose] public section

/-! # Domains, faithful base actions and restrictions on affine charts -/

noncomputable section
open Set
open Function (Injective Surjective)
open scoped Classical
namespace SharpPeriods.PureProjection
open PureNormalization (Poly eval System)
open PureCurve (P L)
variable {I R:Type} [CommRing R] [Algebra ℂ R] (p:I→R) (i j:I)

open PureProj (patch join left right)
open SmoothProj (basic prod_basic)
open Koszul (Face prodAt)
variable [LinearOrder I]

abbrev W:=patch p (basic i)
abbrev O:=patch p (join i j)
omit [LinearOrder I] in
theorem mem:i∈(basic i).val:=Finset.mem_singleton_self _
abbrev x:W p i:=Proj.frac ℂ p _ j i (mem i)
abbrev f:W p i→ₐ[ℂ]O p i j:=Proj.res ℂ p (left i j)
abbrev g:W p j→ₐ[ℂ]O p i j:=Proj.res ℂ p (right i j)
abbrev a:P→ₐ[ℂ]W p i:=Polynomial.aeval (x p i j)
abbrev alg:Algebra P (W p i):=(a p i j).toRingHom.toAlgebra

variable {p i j} [IsDomain R]
omit [LinearOrder I] in
theorem ambient {S:Face I} (h:∀k∈S.val,p k≠0):
    IsDomain (patch p S) ∧ Injective (Proj.incl p S):=by
  have t:prodAt p S.val≠0:=Finset.prod_ne_zero_iff.mpr h
  have:=IsLocalization.Away.isDomain (Proj.Loc p S) t
  exact ⟨inferInstance,IsLocalization.injective (Proj.Loc p S) (powers_le_nonZeroDivisors_of_noZeroDivisors t)⟩

omit [IsDomain R] in
theorem restrict {S U:Face I} (l:S≤U) (v:Injective (Proj.incl p U)):Injective (Proj.res ℂ p l):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have a:Proj.widen ℂ p l z.val=0:=congrArg Subtype.val hz
  obtain ⟨k,t,e⟩:=IsLocalization.Away.surj (prodAt p S.val) z.val
  have h:=congrArg (Proj.widen ℂ p l) e
  rw [map_mul,a,zero_mul,Proj.change_incl] at h
  have q:t=0:=v (h.symm.trans (map_zero _).symm)
  rw [q,map_zero] at e
  exact Subtype.ext ((IsLocalization.Away.algebraMap_isUnit (prodAt p S.val)).pow k |>.mul_right_cancel (e.trans (zero_mul _).symm))

theorem transcendent {U:Type} [CommRing U] [Algebra ℂ U] [IsDomain U] (u:U)
    (e:∀c:ℂ,u≠algebraMap ℂ U c): Injective (Polynomial.aeval u:P→ₐ[ℂ]U):=by
  rw [←transcendental_iff_injective]
  intro a
  let J:=integralClosure ℂ U
  have h:u∈J:=isAlgebraic_iff_isIntegral.mp a
  obtain ⟨z,v⟩:= (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=ℂ) (K:=J)).2 ⟨u,h⟩
  exact e z (congrArg Subtype.val v.symm)

namespace Direction
variable (h:Direction p i j)
include h

omit [LinearOrder I] in
theorem side : IsDomain (W p i) ∧ Injective (Proj.incl p (basic i)):=ambient (by
  intro k t;rw [Finset.mem_singleton.mp t];exact h.nonzero)

theorem joint : IsDomain (O p i j) ∧ Injective (Proj.incl p (join i j)):=ambient (by
  intro k t
  rcases Finset.mem_union.mp t with e|e
  · rw [Finset.mem_singleton.mp e];exact h.nonzero
  rw [Finset.mem_singleton.mp e];exact h.flip.nonzero)

omit [LinearOrder I] in
theorem faithful : Injective (a p i j):=by
  have:=h.side.1
  refine transcendent _ fun c e=>h.east c (h.side.2 ?_)
  have k:Proj.ratio p (basic i) j i (mem i)=algebraMap ℂ (Proj.Loc p (basic i)) c:=congrArg Subtype.val e
  change Proj.coord p (basic i) j=(IsScalarTower.toAlgHom ℂ R (Proj.Loc p (basic i))) (c • p i)
  rw [map_smul,Algebra.smul_def,←k]
  exact (Proj.clear ..).symm
end Direction
end SharpPeriods.PureProjection
