module

public import PeriodSchmidMatrix.Pieces

@[expose] public section

/-! # Compactness and positivity of a rescaled one-variable Hodge decomposition. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidMatrix
open Hodge SchmidScale SchmidSplit
variable {r n : ℕ}

theorem compact (F : Grading upper r) (N Q : Mat r) (d : Fin r → ℤ) (P : ℝ → Pieces r n)
    (per : SchmidNorm.Periodic F N) (deg : ∑i,d i=0)
    (basis : ∀i,Pi.single i 1∈RelativeMonodromy.centered N.mulVecLin (d i))
    (form : ∀t:ℝ, 1≤t → F.H ((t:ℂ)^2*I) = Q*(P t).J)
    (adj : ∀t:ℝ, 1≤t → ∀i, Adjoint Q ((P t).E i) ((P t).E i)) :
    ∃l : Filter ℝ, l.NeBot ∧ l≤atTop ∧ ∃P' : Pieces r n,
      (∀i,Tendsto (fun t => dilation d t*(P t).E i*dilation d t⁻¹) l (𝓝 (P'.E i))) ∧
      Tendsto (fun t => dilation d t⁻¹*Q*dilation d t⁻¹) l (𝓝 (dualForm d Q)) ∧
      (dualForm d Q*P'.J).PosDef ∧ Adjoint (dualForm d Q) P'.G P'.G := by
  have hpos (t : ℝ) (ht : 1≤t) : (Q*(P t).J).PosDef := by
    rw [← form t ht]
    exact F.pos _ (upper_sq ht)
  have hQ : Q.det ≠ 0 := by
    have hp := (hpos 1 le_rfl).isUnit
    rw [isUnit_iff_isUnit_det,det_mul,isUnit_iff_ne_zero] at hp
    exact left_ne_zero_of_mul hp
  obtain ⟨l,hl,ht,B,hB⟩ := cluster F N Q d P per basis form adj
  have h := recombine Q d P l B hB
  have q := (graded d Q (vanishes d Q ht h)).mono_left ht
  have hE (i : Fin n) := recover d Q ht deg q (hB i) hQ
  obtain ⟨P',hp⟩ := collect d P _ hE ht
  have p (i : Fin n) : Tendsto (fun t => changeOp d ((P t).E i) t) l (𝓝 (P'.E i)) := by
    rw [hp]
    exact hE i
  refine ⟨l,hl,ht,P',p,q,?_,?_⟩
  · have unitQ : IsUnit (dualForm d Q) := by
      rw [isUnit_iff_isUnit_det,det_limit d Q ht deg q,isUnit_iff_ne_zero]
      exact hQ
    have unitJ : IsUnit P'.J := IsUnit.of_mul_eq_one _ (square P')
    refine positive_limit (q.mul (diagonal_limit d P P' p _)) ?_ (unitQ.mul unitJ)
    filter_upwards [ht (eventually_ge_atTop (1:ℝ))] with t ht'
    rw [change_product _ _ _ _ (by linarith : t≠0)]
    exact change_positive d (hpos t ht').posSemidef _
  · refine adj_diag _ _ (fun i => adj_limit (p i) q ?_) _
    filter_upwards [ht (eventually_ge_atTop (1:ℝ))] with t ht'
    exact adj_change d (by linarith) (adj t ht' i)

structure Claims : Prop where
  centered : ∀ {r : ℕ} (F : Grading upper r) (N : Mat r), SchmidNorm.Periodic F N →
    ∀ (d : ℤ) (v : Vec r), v ∈ RelativeMonodromy.centered N.mulVecLin d →
    ∃C : ℝ, ∀y : ℝ, 1≤y → F.lengthSq v (y*I) ≤ C*y^d
  compact : ∀ {r n : ℕ} (F : Grading upper r) (N Q : Mat r) (d : Fin r → ℤ) (P : ℝ → Pieces r n),
    SchmidNorm.Periodic F N → (∑i,d i)=0 →
    (∀i,Pi.single i 1∈RelativeMonodromy.centered N.mulVecLin (d i)) →
    (∀t:ℝ, 1≤t → F.H ((t:ℂ)^2*I) = Q*(P t).J) →
    (∀t:ℝ, 1≤t → ∀i, Adjoint Q ((P t).E i) ((P t).E i)) →
    ∃l : Filter ℝ, l.NeBot ∧ l≤atTop ∧ ∃P' : Pieces r n,
      (∀i,Tendsto (fun t => dilation d t*(P t).E i*dilation d t⁻¹) l (𝓝 (P'.E i))) ∧
      Tendsto (fun t => dilation d t⁻¹*Q*dilation d t⁻¹) l (𝓝 (dualForm d Q)) ∧
      (dualForm d Q*P'.J).PosDef ∧ Adjoint (dualForm d Q) P'.G P'.G
  graded : ∀ {r : ℕ} (d : Fin r → ℤ) (Q : Mat r) (l : Filter ℝ) [l.NeBot],
    l≤atTop → (∃B : Mat r,Tendsto (changeForm d Q) l (𝓝 B)) →
    (∀i j,d i+d j<0 → Q i j=0) ∧ Tendsto (changeForm d Q) atTop (𝓝 (dualForm d Q))

theorem verified : Claims where
  centered := growth
  compact := compact
  graded d Q _ _ h hb := by
    obtain ⟨_,h'⟩ := hb
    exact ⟨vanishes d Q h h',graded d Q (vanishes d Q h h')⟩

end SharpPeriods.SchmidMatrix
