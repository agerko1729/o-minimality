module

public import PeriodHodgeWeights.Spaces

@[expose] public section

/-!
# Differentiating the period equations for a rational flat subspace
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
open HodgeBundles HodgeComparison
variable (W : Flag P)

variable (hw : RationalFlat W)
include hw

theorem axis (C : Chart D.M) {s : C.sections} (hs : s ∈ (fibers D W).sections C.U.val)
    (k : Fin C.n) : (D.F.affine C.U).apply (C.d k) s ∈ (fibers D W).sections C.U.val := by
  intro x hx
  obtain ⟨r,b,hb⟩ := exists_frame D W hw x
  obtain ⟨O,hO,w,hh,he,ht⟩ := nearby D hw hb
  obtain ⟨t,Z,_,_,_,hp,_,_,_⟩ := C.near x hx univ univ_mem
  let p := C.path t Z
  change p 0 = x at hp
  have ha : Probe p 0 := C.probe t Z (Etale.zone_zero Z)
  have hq : Tendsto p (𝓝 0) (𝓝 x) := hp ▸ ha.continuous.tendsto
  change D.identify.sectionClass _ x ∈ W x
  rw [← hb.kernel,LinearMap.mem_ker]
  funext i
  rw [section_eq,Pi.zero_apply]
  have ho : p 0 ∈ O := hp.symm ▸ mem_of_mem_nhds hO
  have hd := (hh i).rule p 0 ha ho C.U (C.mem t _) _ _ (C.tangent t Z (Etale.zone_zero Z) k) s
  have hz : (fun z => (w i (p z)).eval s) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hq.eventually ht] with z h
    have hv : D.identify.sectionClass s (p z) ∈ W (p z) := hs _ (C.mem t _)
    rw [← h.kernel,LinearMap.mem_ker] at hv
    exact (section_eq D _ s i).symm.trans (congrFun hv i)
  rw [hp,he,hz.fderiv_eq,fderiv_const_apply,zero_apply] at hd
  exact hd.symm

theorem directions (C : Chart D.M) {s : C.sections} (hs : s ∈ (fibers D W).sections C.U.val)
    (d : Derivation ℂ C.ring C.ring) : (D.F.affine C.U).apply d s ∈ (fibers D W).sections C.U.val := by
  rw [Fields.expand C.coordinates d]
  simp only [map_sum,map_smul,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (axis D W hw C hs i)

end SharpPeriods.HodgeWeights
