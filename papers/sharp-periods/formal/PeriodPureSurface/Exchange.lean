module

public import PeriodPureSurface.Weights

@[expose] public section

/-! # Changing variables on intersections of conformal charts. -/

noncomputable section

open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureSurface

variable {X J : Type} [TopologicalSpace X]

structure Form (c : J → Chart X) where
  a : J → ℂ → Cov
  smooth : ∀i z,z∈(c i).source → ContDiffAt ℝ 1 (a i) z
  change : ∀i j z,z∈domain (c i) (c j) →
    a i z=(a j (trans (c i) (c j) z)).comp (fderiv ℝ (trans (c i) (c j)) z)

namespace Partition
variable [Fintype J] {c : J → Chart X} (r : Partition c) (a : Form c) (i j : J)
def left (z : ℂ) := r.own i z * exterior (r.at' i j) (a.a i) z
def right (z : ℂ) := r.at' i j z * exterior (r.own i) (a.a i) z

theorem away [CompactSpace X] {z : ℂ} (hz : z∉domain (c i) (c j)) :
    r.left a i j z=0 ∧ r.right a i j z=0 := by
  by_cases h : z∈(c i).source
  · have k : c i z∉tsupport (r.w j) := fun b => hz ⟨h,r.supports j b⟩
    have t : r.at' i j=ᶠ[𝓝 z] 0 := locally_zero h k
    have p : z∉tsupport (r.at' i j) := notMem_tsupport_iff_eventuallyEq.mpr t
    simp only [left,right,exterior_off p,(off p).1,mul_zero,zero_mul,and_self]
  have p : z∉tsupport (r.own i) := fun e => h ((r.own_compact i).2 e)
  simp only [left,right,exterior_off p,(off p).1,mul_zero,zero_mul,and_self]

theorem integ [CompactSpace X] : Integrable (r.left a i j) ∧ Integrable (r.right a i j) := by
  obtain ⟨hc,hs⟩ := r.own_compact i
  have h (z) (e : z∈tsupport (r.own i)) := (r.local' i j z (hs e)).of_le (by norm_num : (1:ℕ∞ω)≤2)
  have h' := (r.smooth i).of_le (by norm_num : (1:ℕ∞ω)≤2)
  have t (z) (e : z∈tsupport (r.own i)) := (a.smooth i z (hs e)).continuousAt
  constructor
  · exact (integrable (f:=r.left a i j) hc (fun z e =>
      h'.continuous.continuousAt.mul (exterior_cont (h z e) (t z e)))
      (fun _ e => by rw [left,(off e).1,zero_mul])).2
  exact (integrable (f:=r.right a i j) hc (fun z e =>
    (h z e).continuousAt.mul (exterior_cont h'.contDiffAt (t z e)))
    (fun _ e => by rw [right,exterior_off e,mul_zero])).2

theorem pull (hc : Conformal c) {z : ℂ} (h : z∈domain (c i) (c j)) :
    r.left a i j z = |(fderiv ℝ (trans (c i) (c j)) z).det| * r.right a j i (trans (c i) (c j) z) := by
  let g := trans (c i) (c j)
  have hg := hc i j z h
  have t : fderiv ℝ (r.at' i j) z = (fderiv ℝ (r.own j) (g z)).comp (fderiv ℝ g z) := by
    rw [(cut_near _ _ (next h)).fderiv_eq]
    exact (transition h hg (r.local' j j)).2
  have b : r.own i z = r.at' j i (g z) :=
    (cut_near _ _ h.1).self_of_nhds.trans (congrArg (r.w i) (same h).symm)
  have p : 0 ≤ (fderiv ℝ g z).det := by rw [jacobian hg.differentiableAt]; exact normSq_nonneg _
  rw [left,right,exterior,exterior,b,t,a.change i j z h,change,abs_of_nonneg p]
  ring

theorem exchange [CompactSpace X] (hc : Conformal c) :
    (∫z,r.left a i j z)=(∫z,r.right a j i z) := by
  let g := trans (c i) (c j)
  have hd (x : ℂ) (h : x∈g.source) := ((hc i j x h).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume g.open_source.measurableSet
    (fun x h => (hd x h).hasFDerivWithinAt) g.injOn (r.right a j i)
  rw [g.image_source_eq_target,target] at e
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => (r.away a i j h).1),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => (r.away a j i h).2),e]
  exact setIntegral_congr_fun g.open_source.measurableSet (fun _ h => r.pull a i j hc h)

end Partition
end SharpPeriods.PureSurface
