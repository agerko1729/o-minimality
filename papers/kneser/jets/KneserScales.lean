import KneserRates
import AbelFormalization.LogBound

/-!
# Ordering the finite family of logarithmic scales
-/

set_option autoImplicit false

noncomputable section
namespace KneserRates

open Filter KneserJets AbelFormalization
open scoped Topology

def depth (u : Seq) (j : ℕ) : Seq := fun n => Real.log^[j] (u n)

@[simp] theorem depth_zero (u : Seq) : depth u 0 = u := rfl

theorem depth_succ (u : Seq) (j : ℕ) :
    depth u (j+1) = fun n => Real.log (depth u j n) := by
  ext n; exact Function.iterate_succ_apply' _ _ _

theorem depth_add (u : Seq) (i j : ℕ) : depth u (i+j) = depth (depth u i) j := by
  ext n; simp only [depth, add_comm i j, Function.iterate_add_apply]

variable {u v : Seq}

theorem depth_top (hu : Tendsto u atTop atTop) (j : ℕ) :
    Tendsto (depth u j) atTop atTop := by
  induction j with
  | zero => exact hu
  | succ j ih => rw [depth_succ]; exact Real.tendsto_log_atTop.comp ih

theorem depth_tower (hu : Tendsto u atTop atTop) (j : ℕ) : Tower j (depth u) := by
  refine ⟨fun i _ => depth_top hu i, ?_⟩
  intro i _
  rw [depth_succ]
  filter_upwards [(depth_top hu i).eventually_gt_atTop 0] with n hn
  exact (Real.exp_log hn).symm

theorem gap_lt (h : Gap u v) (hv : Tendsto v atTop atTop) :
    ∀ᶠ n in atTop, u n < v n := by
  filter_upwards [(h 1).eventually_lt_const zero_lt_one, hv.eventually_gt_atTop 0] with n hn hp
  simpa [div_lt_iff₀ hp] using hn

theorem gap_mono {z : Seq} (hg : Gap u v) (hz : ∀ᶠ n in atTop, v n ≤ z n)
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) : Gap u z := by
  intro d
  apply squeeze_zero' _ _ (hg d)
  · filter_upwards [hu.eventually_ge_atTop 0, hv.eventually_ge_atTop 0, hz] with n ha hb hc
    exact div_nonneg (pow_nonneg ha d) (hb.trans hc)
  · filter_upwards [hu.eventually_ge_atTop 0, hv.eventually_gt_atTop 0, hz] with n ha hb hc
    exact div_le_div_of_nonneg_left (pow_nonneg ha d) hb hc

theorem depth_le (hu : Tendsto u atTop atTop) (j : ℕ) :
    ∀ᶠ n in atTop, depth u j n ≤ u n := by
  induction j with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ j ih =>
    rw [depth_succ]
    filter_upwards [(depth_top hu j).eventually_gt_atTop 0, ih] with n hn hi
    exact (Real.log_le_sub_one_of_pos hn).trans (by linarith)

theorem band_self (hu : Tendsto u atTop atTop) : Band u u := by
  refine ⟨hu,1,1,one_pos,one_pos,?_⟩
  filter_upwards [hu.eventually_ge_atTop 1] with n hn
  constructor <;> nlinarith

theorem band_poly {M : Seq} (hu : Band u v) (hm : ∀ᶠ n in atTop, u n ≤ M n) : Poly M v := by
  have ht := hu.1
  have hv := hu.grows
  obtain ⟨_,c,C,_,_,h⟩ := hu
  refine ⟨3, ?_⟩
  filter_upwards [ht.eventually_ge_atTop C, ht.eventually_ge_atTop 0, hv.eventually_ge_atTop 0,
    hm, h] with n hc ha hb he h
  simp only [Pi.one_apply, abs_one, mul_one, abs_of_nonneg hb]
  calc
    _ ≤ C * u n ^ 2 := h.2
    _ ≤ u n ^ 3 := by nlinarith
    _ ≤ _ := pow_le_pow_left₀ ha he _

theorem gap_log (hu : Tendsto u atTop atTop) : Gap (depth u 1) u := by
  intro d
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero
  simpa [depth, Function.comp_def] using h.comp hu

theorem gap_depth (hu : Tendsto u atTop atTop) {i j : ℕ} (hij : i < j) :
    Gap (depth u j) (depth u i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h : depth u (i+1+k) = depth (depth u (i+k)) 1 := by
    rw [← depth_add, add_right_comm]
  rw [h]
  have hl := depth_le (depth_top hu i) k
  rw [← depth_add] at hl
  exact gap_mono (gap_log (depth_top hu _)) hl (depth_top (depth_top hu _) _) (depth_top hu _)

theorem abel_shift {A : ℝ → ℝ} (hA : IsAbel A) (hu : Tendsto u atTop atTop) (j : ℕ) :
    ∀ᶠ n in atTop, A (u n) = A (depth u j n) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    filter_upwards [ih, (depth_top hu (j+1)).eventually_gt_atTop 0,
      (depth_tower hu (j+1)).2 j (by omega)] with n he hp hex
    rw [he, hex, ← E, hA.abel _ hp, Nat.cast_succ]
    ring

/-- The Abel coordinate of a block is slower than every scale at fixed depth
in that block, even though the coordinate is evaluated at its original point. -/
theorem gap_abel {A : ℝ → ℝ} (hA : IsAbel A) (hu : Tendsto u atTop atTop) (j : ℕ) :
    Gap (A ∘ u) (depth u j) := by
  obtain ⟨R, C, _, hb⟩ := hA.exists_log_upper_bound
  let v := depth u j
  have hv : Tendsto v atTop atTop := depth_top hu j
  have hw : Tendsto (fun n => Real.log (v n)) atTop atTop := Real.tendsto_log_atTop.comp hv
  have ht := (hA.tendsto_atTop.comp hu).eventually_ge_atTop 0
  have hs : ∀ᶠ n in atTop, (A ∘ u) n ≤ Real.log (v n)^2 := by
    filter_upwards [abel_shift hA hu j, hv.eventually_ge_atTop R, hw.eventually_ge_atTop 2,
      hw.eventually_ge_atTop (C+j)] with n he hR h2 hC
    change A (u n) = A (v n) + j at he
    change A (u n) ≤ _
    nlinarith [hb _ hR]
  intro d
  apply squeeze_zero' _ _ (gap_log hv (2*d))
  · filter_upwards [ht, hv.eventually_ge_atTop 0] with n ha hb
    exact div_nonneg (pow_nonneg ha _) hb
  · filter_upwards [ht, hv.eventually_ge_atTop 0, hs] with n ha hb hc
    change _ ≤ Real.log (v n) ^ (2*d) / v n
    rw [pow_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hc _) hb

/-- Freeze a finite family at one index after all comparisons have stabilized. -/
theorem sort_scales {ι : Type*} [Finite ι] {h : ℕ} (hc : Nat.card ι = h)
    (Z : ι → Seq) (hz : ∀ i, Tendsto (Z i) atTop atTop)
    (hg : ∀ i j, i ≠ j → Gap (Z i) (Z j) ∨ Gap (Z j) (Z i)) :
    ∃ e : Fin h ≃ ι, ∀ i j, i < j → Gap (Z (e j)) (Z (e i)) := by
  classical
  have hd : ∀ᶠ n in atTop, ∀ i j, Gap (Z i) (Z j) → Z i n < Z j n := by
    simp only [eventually_all]
    exact fun i j hij => gap_lt hij (hz j)
  obtain ⟨n,hn⟩ := hd.exists
  let f (i) := -Z i n
  have hi : Function.Injective f := by
    intro i j he
    by_contra h'
    have he' : Z i n = Z j n := neg_inj.mp he
    rcases hg i j h' with ha | hb
    · exact (hn _ _ ha).ne he'
    · exact (hn _ _ hb).ne he'.symm
  let := LinearOrder.lift' f hi
  let := Fintype.ofFinite ι
  let e := Fintype.orderIsoFinOfCardEq ι (by simpa using hc : Fintype.card ι = h)
  refine ⟨e.toEquiv, fun i j hij => ?_⟩
  have ht : - Z (e i) n < - Z (e j) n := e.strictMono hij
  rcases hg (e j) (e i) (e.injective.ne hij.ne.symm) with ha | hb
  · exact ha
  · exact ((not_lt_of_ge (neg_lt_neg_iff.mp ht).le) (hn _ _ hb)).elim

end KneserRates
