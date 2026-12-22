module

public import DulacOmin.FamiliesScale
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# A bounded coordinate on the real line

For `R > 1` the map `x ↦ R*x / sqrt (R² - 1 + x²)` has globally
positive derivative, fixes ±1, and has image in (-R,R). Both the
map and its derivative are semialgebraic.
-/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {R : ℝ}

def den (R x : ℝ) := Real.sqrt (R^2-1+x*x)
def squash (R x : ℝ) := R*x / den R x
def speed (R x : ℝ) := R*(R^2-1)/(den R x)^3
def unsquash (R : ℝ) := Function.invFun (squash R)

theorem radicand_pos (hR : 1 < R) (x : ℝ) : 0 < R^2-1+x*x := by
  nlinarith [sq_nonneg x]

theorem den_pos (hR : 1 < R) (x : ℝ) : 0 < den R x :=
  Real.sqrt_pos.mpr (radicand_pos hR x)

theorem den_sq (hR : 1 < R) (x : ℝ) : (den R x)^2 = R^2-1+x*x :=
  Real.sq_sqrt (radicand_pos hR x).le

theorem den_analytic (hR : 1 < R) (x : ℝ) : AnalyticAt ℝ (den R) x :=
  (Real.contDiffAt_sqrt (radicand_pos hR x).ne').analyticAt.comp_of_eq
    (analyticAt_const.add (analyticAt_id.mul analyticAt_id)) rfl

theorem squash_analytic (hR : 1 < R) (x : ℝ) : AnalyticAt ℝ (squash R) x :=
  (analyticAt_const.mul analyticAt_id).div (den_analytic hR x) (den_pos hR x).ne'

theorem speed_analytic (hR : 1 < R) (x : ℝ) : AnalyticAt ℝ (speed R) x :=
  analyticAt_const.div ((den_analytic hR x).pow 3) (pow_ne_zero _ (den_pos hR x).ne')

theorem speed_pos (hR : 1 < R) (x : ℝ) : 0 < speed R x :=
  div_pos (mul_pos (zero_lt_one.trans hR) (by nlinarith)) (pow_pos (den_pos hR x) _)

theorem squash_deriv (hR : 1 < R) (x : ℝ) : HasDerivAt (squash R) (speed R x) x := by
  have hd : HasDerivAt (den R) ((1*x+x*1)/(2*den R x)) x :=
    (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_add (R^2-1)).sqrt
      (radicand_pos hR x).ne'
  have hs := ((hasDerivAt_id' x).const_mul R).div hd (den_pos hR x).ne'
  apply hs.congr_deriv
  unfold speed
  field_simp [(den_pos hR x).ne']
  rw [den_sq hR x]
  ring

theorem squash_mono (hR : 1 < R) : StrictMono (squash R) :=
  strictMono_of_hasDerivAt_pos (squash_deriv hR) (speed_pos hR)

theorem squash_bound (hR : 1 < R) (x : ℝ) : |squash R x| < R := by
  have h : |x| < den R x := by
    rw [abs_lt]
    constructor <;> nlinarith [den_sq hR x,den_pos hR x]
  rw [squash,abs_div,abs_mul,abs_of_pos (zero_lt_one.trans hR),abs_of_pos (den_pos hR x),
    div_lt_iff₀ (den_pos hR x)]
  exact mul_lt_mul_of_pos_left h (zero_lt_one.trans hR)

theorem squash_unit (hR : 1 < R) : squash R (-1) = -1 ∧ squash R 1 = 1 := by
  have hp := zero_lt_one.trans hR
  simp [squash,den,Real.sqrt_sq hp.le,hp.ne']

theorem squash_unit_iff (hR : 1 < R) (x : ℝ) : |squash R x| < 1 ↔ |x| < 1 := by
  have hm := squash_mono hR
  have he := squash_unit hR
  rw [abs_lt,abs_lt]
  exact and_congr (by rw [← he.1,hm.lt_iff_lt,he.1]) (by rw [← he.2,hm.lt_iff_lt,he.2])

theorem squash_inverse (hR : 1 < R) {x : ℝ} (hx : |x| < 1) :
    squash R (unsquash R x) = x := by
  have hc : Continuous (squash R) := continuous_iff_continuousAt.mpr
    fun y => (squash_analytic hR y).continuousAt
  have he := squash_unit hR
  have hm : x ∈ Icc (squash R (-1)) (squash R 1) := by
    rw [he.1,he.2]
    exact Ioo_subset_Icc_self (abs_lt.mp hx)
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn hm
  exact Function.invFun_eq ⟨y,hy⟩

theorem unsquash_deriv (hR : 1 < R) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (unsquash R) (speed R (unsquash R x))⁻¹ x := by
  have he : ∀ᶠ y in 𝓝 x, squash R (unsquash R y) = y :=
    (isOpen_Ioo.eventually_mem (abs_lt.mp hx)).mono fun _ hy => squash_inverse hR (abs_lt.mpr hy)
  have hm := squash_mono hR
  have hc : ContinuousAt (unsquash R) x := by
    intro U hU
    obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    have hleft := (hm hl).trans_eq (squash_inverse hR hx)
    have hright := (squash_inverse hR hx).symm.trans_lt (hm hu)
    change ∀ᶠ y in 𝓝 x, unsquash R y ∈ U
    filter_upwards [Ioo_mem_nhds hleft hright,he] with y hy hey
    exact hsub ⟨hm.lt_iff_lt.mp (hy.1.trans_eq hey.symm),hm.lt_iff_lt.mp (hey.trans_lt hy.2)⟩
  exact HasDerivAt.of_local_left_inverse hc (squash_deriv hR _) (speed_pos hR _).ne' he

end Speissegger.Recovery
