module

public import PeriodSchmidMatrix.Projectors

@[expose] public section

/-! # Compactness for signed projections and the full limit of the rescaled form. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidMatrix
open Hodge SchmidScale SchmidSplit
variable {r n : ℕ}

theorem upper_sq {t : ℝ} (h : 1≤t) : (t:ℂ)^2*I ∈ upper := by
  have ht : 0<t^2 := by positivity
  simpa [upper,←ofReal_pow] using ht

theorem cluster (F : Grading upper r) (N Q : Mat r) (d : Fin r → ℤ) (P : ℝ → Pieces r n)
    (per : SchmidNorm.Periodic F N)
    (basis : ∀i,Pi.single i 1∈RelativeMonodromy.centered N.mulVecLin (d i))
    (form : ∀t:ℝ, 1≤t → F.H ((t:ℂ)^2*I) = Q*(P t).J)
    (adj : ∀t:ℝ, 1≤t → ∀i, Adjoint Q ((P t).E i) ((P t).E i)) :
    ∃l : Filter ℝ,l.NeBot ∧ l≤atTop ∧ ∃B : Fin n → Mat r,
      ∀k,Tendsto (fun t => changeForm d (Q*(P t).E k) t) l (𝓝 (B k)) := by
  let l := Ultrafilter.of (atTop : Filter ℝ)
  have lt : (l:Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨l,inferInstance,lt,?_⟩
  choose C hc using fun i => basis_bound d F N per i (basis i)
  have aux (k : Fin n) (i j : Fin r) :
      ∃x : ℂ, Tendsto (fun t => changeForm d (Q*(P t).E k) t i j) l (𝓝 x) := by
    let f := fun t => changeForm d (Q*(P t).E k) t i j
    have b : Metric.closedBall 0 (C i+C j) ∈ Ultrafilter.map f l := by
      change ∀ᶠ t in (l:Filter ℝ), f t ∈ Metric.closedBall 0 (C i+C j)
      filter_upwards [lt (eventually_ge_atTop (1:ℝ))] with t ht
      rw [Metric.mem_closedBall,dist_zero_right]
      have pos := F.pos _ (upper_sq ht)
      rw [form t ht] at pos
      refine (signed_bound d Q (P t) pos k (adj t ht k) t i j).trans ?_
      rw [←form t ht]
      exact add_le_add (hc i t ht) (hc j t ht)
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _
      (le_principal_iff.mpr b)
    exact ⟨x,hx⟩
  choose x hx using aux
  exact ⟨x,fun k => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hx k i)⟩

theorem recombine (Q : Mat r) (d : Fin r → ℤ) (P : ℝ → Pieces r n) (l : Filter ℝ)
    (B : Fin n → Mat r)
    (h : ∀k,Tendsto (fun t => changeForm d (Q*(P t).E k) t) l (𝓝 (B k))) :
    Tendsto (changeForm d Q) l (𝓝 (∑k,B k)) := by
  have h' := tendsto_finsetSum Finset.univ (fun k _ => h k)
  change Tendsto (fun t => changeForm d Q t) _ _
  simpa only [changeForm,←Finset.sum_mul,←Finset.mul_sum,Pieces.total,mul_one] using h'

variable (d : Fin r → ℤ) (Q : Mat r) {l : Filter ℝ} [l.NeBot] (hl : l≤atTop)
include hl in
theorem vanishes {B : Mat r} (h : Tendsto (changeForm d Q) l (𝓝 B))
    (i j : Fin r) (hd : d i+d j<0) : Q i j=0 := by
  have he := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
  have he' := ((tendsto_zpow_atTop_zero hd).mono_left hl).smul he
  rw [zero_smul] at he'
  apply tendsto_nhds_unique tendsto_const_nhds
    (he'.congr' (show (fun t => t^(d i+d j) • changeForm d Q t i j) =ᶠ[l]
      (fun _ => Q i j) from ?_))
  filter_upwards [hl (eventually_gt_atTop (0:ℝ))] with t ht
  rw [change_apply _ _ _ ht.ne',smul_smul,←zpow_add₀ ht.ne',add_neg_cancel,
    zpow_zero,one_smul]

theorem graded (h : ∀i j,d i+d j<0 → Q i j=0) :
    Tendsto (changeForm d Q) atTop (𝓝 (dualForm d Q)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have a : (fun t:ℝ => t^(-(d i+d j)) • Q i j) =ᶠ[atTop]
      (fun t => changeForm d Q t i j) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (change_apply _ _ _ ht.ne' i j).symm
  refine Tendsto.congr' a ?_
  rcases lt_trichotomy (d i+d j) 0 with neg|z|pos
  · simp [dualForm,h i j neg]
  · simp [dualForm,z]
  · simpa only [dualForm,ite_eq_right pos.ne',zero_smul] using
      (tendsto_zpow_atTop_zero (𝕜 := ℝ) (neg_neg_of_pos pos)).smul
        (tendsto_const_nhds (x := Q i j))

end SharpPeriods.SchmidMatrix
