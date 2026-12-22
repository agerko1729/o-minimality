module

public import Speissegger.Recovery.Change
public import Speissegger.Recovery.Compact

@[expose] public section

/-! # Analyticity through the closed square is enough -/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {R : ℝ} {L : Set Atom} {A : Type} [NormedAddCommGroup A]
  [NormedSpace ℝ A] {B : Set A} {V : A × Plane → Plane}

theorem outer_radius (hB : IsCompact B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    ∃ R > (1:ℝ), AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) R) := by
  let g := fun w : ℝ × (A × Plane) => (w.2.1,w.1 • w.2.2)
  have hg : Continuous g := continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd)
  have hc : ∀ᶠ r : ℝ in 𝓝 1, ∀ z ∈ B ×ˢ Metric.closedBall (0 : Plane) 1,
      AnalyticAt ℝ V (g (r,z)) := by
    apply (hB.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    intro z hz
    have he : g (1,z) = z := by simp [g]
    have ht : Tendsto g (𝓝 (1,z)) (𝓝 (g (1,z))) := hg.continuousAt
    rw [he] at ht
    exact ht.eventually (ha z hz).eventually_analyticAt
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc
  obtain ⟨R,hR,hRu⟩ := exists_between hu
  have hpos := zero_lt_one.trans hR
  refine ⟨R,hR,?_⟩
  rintro ⟨a,z⟩ ⟨hb,hz⟩
  have hi : R⁻¹ • z ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
      inv_mul_le_iff₀ hpos,mul_one]
    exact mem_closedBall_zero_iff.mp hz
  simpa only [g,smul_inv_smul₀ hpos.ne'] using
    (hsub ⟨hl.trans hR,hRu⟩ (a,R⁻¹ • z) ⟨hb,hi⟩)

theorem closedSquare_definable (r : ℝ) : Definable L (Metric.closedBall (0:Plane) r) := by
  let p := DefMap.var (T := L) (X := ℝ)
  have h : Definable L (Icc (-r) r) := by
    have hn := ((p.less (DefMap.const (-r))).compl).inter
      (((DefMap.const r).less p).compl)
    have he : Icc (-r) r = {a : ℝ | -r ≤ a ∧ a ≤ r} := rfl
    rw [he]
    simpa only [compl_ofPred,not_lt,← ofPred_and,id_eq] using hn
  let q := DefMap.var (T := L) (X := Plane)
  have he : Metric.closedBall (0:Plane) r = {z | z.1 ∈ Icc (-r) r ∧ z.2 ∈ Icc (-r) r} := by
    ext z
    simp only [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le,
      mem_ofPred_eq,mem_Icc]
  rw [he]
  exact (q.fst.test h).inter (q.snd.test h)

theorem transform_analytic (hR : 1 < R)
    (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) R)) :
    AnalyticOnNhd ℝ (transform R V) (B ×ˢ univ) := by
  intro w hw
  let q := fun z : A × Plane => (z.1,direct R z.2)
  have hq : AnalyticAt ℝ q w :=
    analyticAt_fst.prod ((direct_analytic hR _).comp analyticAt_snd)
  have hv := (h (q w)
    ⟨hw.1,Metric.ball_subset_closedBall (direct_bound hR _)⟩).comp hq
  have hp : AnalyticAt ℝ (fun z : A × Plane => speed R z.2.1) w :=
    (speed_analytic hR _).comp (analyticAt_fst.comp analyticAt_snd)
  have hm : AnalyticAt ℝ (fun z : A × Plane => speed R z.2.2) w :=
    (speed_analytic hR _).comp (analyticAt_snd.comp analyticAt_snd)
  exact ((analyticAt_fst.comp hv).div hp (speed_pos hR _).ne').prod
    ((analyticAt_snd.comp hv).div hm (speed_pos hR _).ne')

end Speissegger.Recovery
