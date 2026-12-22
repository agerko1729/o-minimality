import EndpointRules
import DulacOmin.EndpointsCompact
import DulacOmin.EndpointsDomains

/-!
# Comparing the endpoint of a differential equation with a coded function

The comparison only uses the field on the closed time interval.
In particular, a formula with absolute values at the ends need not
be analytic through them. Local uniqueness along one solution of
the analytic model determines the endpoint of every competitor.
-/

noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge

namespace DulacOmin.EndpointExpansion

set_option autoImplicit false

variable {P : Type}

/-- Terminal value for the written equation on the normalized interval. -/
def Terminal (f : P × Dulac.Plane → ℝ) (w : P × ℝ) (y : ℝ) : Prop :=
  ∃ z : ℝ → ℝ, z 0 = w.2 ∧ z 1 = y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f (w.1, t, z t)) t

def value (f : P × Dulac.Plane → ℝ) (w : P × ℝ) : ℝ :=
  Classical.epsilon (Terminal f w)

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem terminal_unique {F : P × Dulac.Plane → ℝ} {w : P × ℝ}
    {z : ℝ → ℝ} (hs : Solves F w z) {y : ℝ} (hy : Terminal F w y) : y = z 1 := by
  obtain ⟨u, h0, rfl, hu⟩ := hy
  let a := fun t => (t,z t)
  let b := fun t => (t,u t)
  let V := fun x => lift F (w.1,x)
  have da (t) (ht : t ∈ Time) : HasDerivAt a (V (a t)) t := (hs.lifted t ht).1
  have db (t) (ht : t ∈ Time) : HasDerivAt b (V (b t)) t :=
    (hasDerivAt_id' t).prodMk (hu t ht)
  have ca : ContinuousOn a Time := fun t ht => (da t ht).continuousAt.continuousWithinAt
  have cb : ContinuousOn b Time := fun t ht => (db t ht).continuousAt.continuousWithinAt
  let S := {t ∈ Time | a t = b t}
  have hc : IsClosed S := isClosed_Icc.isClosed_eq ca cb
  have ne : S.Nonempty := ⟨0, ⟨le_rfl,zero_le_one⟩, Prod.ext rfl (hs.1.trans h0.symm)⟩
  obtain ⟨s, ⟨ht, he⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hc
    (show S ⊆ Time from fun _ h => h.1)).exists_isGreatest ne
  by_cases hend : s = 1
  · subst s
    exact (congrArg Prod.snd he).symm
  have lt : s < 1 := lt_of_le_of_ne ht.2 hend
  have hv : ContDiffAt ℝ 1 V (a s) :=
    (hs.lifted s ht).2.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨K,U,hU,hK⟩ := hv.exists_lipschitzOnWith
  have hp : ∀ᶠ t in 𝓝 s, a t ∈ U ∧ b t ∈ U :=
    Filter.inter_mem ((da s ht).continuousAt hU) ((db s ht).continuousAt (he ▸ hU))
  obtain ⟨l,r,hlr,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨t,hst,htr⟩ := exists_between (lt_min lt hlr.2)
  have hT : Icc s t ⊆ Time := Icc_subset_Icc ht.1 (htr.le.trans (min_le_left _ _))
  have hin (x) (hx : x ∈ Icc s t) : a x ∈ U ∧ b x ∈ U :=
    hr ⟨hlr.1.trans_le hx.1, hx.2.trans_lt (htr.trans_le (min_le_right _ _))⟩
  have eq : EqOn a b (Icc s t) := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => V) (s := fun _ => U) (fun _ _ => hK) (ca.mono hT)
    (fun x hx => (da x (hT (Ico_subset_Icc_self hx))).hasDerivWithinAt)
    (fun x hx => (hin x (Ico_subset_Icc_self hx)).1) (cb.mono hT)
    (fun x hx => (db x (hT (Ico_subset_Icc_self hx))).hasDerivWithinAt)
    (fun x hx => (hin x (Ico_subset_Icc_self hx)).2) he
  have hts := right_mem_Icc.mpr hst.le
  exact (hst.not_ge (hmax ⟨hT hts,eq hts⟩)).elim

variable [FiniteDimensional ℝ P]

/-- Certification of one model on one open domain. -/
structure Certified (T : Set Atom) (U : Set (P × ℝ)) (f : P × Dulac.Plane → ℝ) : Prop where
  domain : IsOpen U
  chart : Nonempty (Chart ∅ U)
  terminal : ∀ w ∈ U, ∀ y, Terminal f w y ↔ value f w = y
  analytic : AnalyticOnNhd ℝ (value f) U
  code : Code T U (value f)

theorem certify {T : Set Atom} {U : Set (P × ℝ)} {f F : P × Dulac.Plane → ℝ}
    (ho : IsOpen U) (hC : Nonempty (Chart ∅ U)) (hsol : U ⊆ valid F)
    (he : ∀ w ∈ U, ∀ t ∈ Time, ∀ z, F (w.1,t,z) = f (w.1,t,z))
    (hc : Code T U (endpoint F)) : Certified T U f := by
  have iff_end (w) (hw : w ∈ U) (y) : Terminal f w y ↔ endpoint F w = y := by
    have hs := solves (hsol hw)
    constructor
    · rintro ⟨z, h0, h1, hd⟩
      have hz : Terminal F w y := ⟨z, h0, h1, fun t ht => by
        rw [he w hw t ht]; exact hd t ht⟩
      exact (terminal_unique hs hz).symm
    · intro h
      exact ⟨solution F w, hs.1, h, fun t ht => by
        rw [← he w hw t ht]; exact (hs.2 t ht).1⟩
  have eq : EqOn (endpoint F) (value f) U := by
    intro w hw
    apply (iff_end w hw _).mp
    exact Classical.epsilon_spec ⟨_, (iff_end w hw _).mpr rfl⟩
  refine ⟨ho,hC,?_,?_,hc.congr ho eq⟩
  · intro w hw y; rw [iff_end w hw, eq hw]
  · intro w hw
    apply (analytic_endpoint (hsol hw)).congr
    filter_upwards [ho.mem_nhds hw] with v hv using eq hv

end DulacOmin.EndpointExpansion
