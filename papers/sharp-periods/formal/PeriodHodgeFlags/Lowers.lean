module

public import PeriodHodgeFlags.Probe

@[expose] public section

/-!
# Griffiths transversality for the algebraic connection
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open Hodge (Vec)
open HodgeWeights (Flag Realizes)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
  (W T : Flag P) (A B : Part D.M)

open HodgeWeights (fibers)
variable (ht : Transverse D W T)
include ht

theorem axis (C : Chart D.M) {s : C.sections} (hs : s ∈ (fibers D W).sections C.U.val)
    (k : Fin C.n) : (D.F.affine C.U).apply (C.d k) s ∈ (fibers D T).sections C.U.val := by
  intro x hx
  obtain ⟨L,hL,_⟩ := solutions D.F x univ_mem
  obtain ⟨t,Z,_,_,_,hp,_,_,_⟩ := C.near x hx univ univ_mem
  let p := C.path t Z
  change p 0 = x at hp
  have h := lowered D W T L (C.probe t Z (Etale.zone_zero Z))
    (show p 0 ∈ L.O from hp.symm ▸ hL) (C.mem t _) s ht hs (C.tangent t Z (Etale.zone_zero Z) k)
  change D.identify.sectionClass _ (p 0) ∈ T (p 0) at h
  rwa [hp] at h

theorem directions (C : Chart D.M) {s : C.sections} (hs : s ∈ (fibers D W).sections C.U.val)
    (d : Derivation ℂ C.ring C.ring) : (D.F.affine C.U).apply d s ∈ (fibers D T).sections C.U.val := by
  rw [Fields.expand C.coordinates d]
  simp only [map_sum,map_smul,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (axis D W T ht C hs i)

theorem lowers (ha : Realizes D W A) (hb : Realizes D T B) : A.Lowers B D.F := by
  intro U d v
  let s := Map.app A.i U.val v
  change (D.F.affine U).apply d s ∈ (Map.app B.i U.val).range
  rw [HodgeWeights.sections D T hb]
  intro x hx
  obtain ⟨C,hc,hi⟩ := shrink D.M U.val (Schemes.origin x) hx
  have h : C.U ≤ U := hi
  have hm : Stalk.cut D.M hi s ∈ (fibers D W).sections C.U.val := by
    rw [← HodgeWeights.sections D W ha,show Stalk.cut D.M hi s = _ from Map.cut A.i hi v]
    exact ⟨_,rfl⟩
  have he := directions D W T ht C hm (Op.prolong U C.U h d) x hc
  rw [← D.F.res h (Op.related U C.U h d)] at he
  rwa [MixedStalks.restrict_value x hi hc] at he

end SharpPeriods.HodgeFlags
