module

public import Speissegger.Profiles.Grid

@[expose] public section

/-! # Replacing powers of one sign by a single small argument -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Profiles

variable {α J : Type} [Fintype J] {U : Generic α}

omit [Fintype J] in
theorem bounded_parameter (u : α → J → ℂ) (h : ∀ a i, ‖u a i‖ ≤ 1) :
    ∃ b, Tendsto (fun t : Line α => u t.1) U.base (𝓝 b) := by
  have he (i) : ∃ b, Tendsto (fun t : Line α => u t.1 i) U.line (𝓝 b) := by
    have hh : Metric.closedBall (0:ℂ) 1 ∈ U.line.map (fun t => u t.1 i) := by
      change ∀ᶠ t : Line α in U.line, u t.1 i ∈ Metric.closedBall 0 1
      exact .of_forall fun t => by simpa only [Metric.mem_closedBall,dist_zero_right] using h t.1 i
    obtain ⟨b,_,hb⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds' _ hh
    exact ⟨b,hb⟩
  choose b hb using he
  exact ⟨b,parameter_limit (tendsto_pi_nhds.mpr hb)⟩

/-- All nonconstant powers in the list have limit zero. -/
structure Powers (C : Clock U) (J : Type) [Fintype J] where
  term : J → Base.Term α
  point : J → ℂ
  limit : ∀ i, Tendsto (C.value (term i)) U.line (𝓝 (point i))
  vanishes : ∀ i, (term i).weight ≠ 0 → point i = 0
  step : ℚ
  pos : 0 < step
  k : J → ℕ
  positive : ∀ i, 0 < k i
  rate : ∀ i, (term i).weight ≠ 0 → |((term i).weight:ℝ)| = (step:ℝ)* k i

namespace Powers
variable {C : Clock U} (S : Powers C J)

def value (t : Line α) (i : J) := C.value (S.term i) t
def coeff (a : α) (i : J) := (S.term i).coefficient a (C.center a)
def chosen (r : ℚ) (i : J) := ((S.term i).weight:ℝ) = (r:ℝ) * S.k i

open Classical in
def group (r : ℚ) (a : α) (i : J) := if S.chosen r i then S.coeff a i else 0

def scale (r : ℚ) (a : α) := strength S.k (S.group r a)
def scaled (r : ℚ) (t : Line α) := S.scale r t.1 * |C.offset t| ^ (r:ℝ)
def normed (r : ℚ) (a : α) := normalized S.k (S.group r a)

theorem expr (r : ℚ) : RealExpr U (S.scaled r) :=
  (RealExpr.parameter U (S.scale r)).mul (C.expr_offset.absPower r)

theorem value_eq {r : ℚ} {i : J} (h : S.chosen r i) {t : Line α}
    (ht : C.τ t = |C.offset t|) :
    S.value t i = S.coeff t.1 i * ↑((|C.offset t| ^ (r:ℝ)) ^ S.k i) := by
  unfold value Clock.value Base.Term.eval coeff
  rw [ht,h,Real.rpow_mul_natCast (abs_nonneg _)]

theorem normed_limit (r : ℚ) :
    ∃ b, Tendsto (fun t : Line α => S.normed r t.1) U.base (𝓝 b) :=
  bounded_parameter _ fun a i => (normalized_spec S.k (S.group r a) i (S.positive i)).1

theorem constant_limit : Tendsto (fun t : Line α => S.group 0 t.1) U.base (𝓝 S.point) := by
  apply parameter_limit
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : (S.term i).weight = 0
  · have h : S.chosen 0 i := by simp [chosen,hi]
    refine (S.limit i).congr' (.of_forall fun t => ?_)
    simp [group, h, Clock.value, Base.Term.eval, coeff,hi]
  have h : ¬ S.chosen 0 i := by simpa [chosen] using hi
  simp only [S.vanishes i hi,group,ite_eq_right h]
  exact tendsto_const_nhds

theorem scaled_limit {r : ℚ} (hr : r ≠ 0) : Tendsto (S.scaled r) U.base (𝓝 0) := by
  apply real_limit (S.expr r)
  refine strength_limit S.k S.positive (fun t : Line α => S.group r t.1)
    (fun t => |C.offset t| ^ (r:ℝ)) (.of_forall fun t => Real.rpow_nonneg (abs_nonneg _) _) ?_
  intro i
  by_cases hi : S.chosen r i
  · have hn : (S.term i).weight ≠ 0 := by
      have hh : (r:ℝ) * S.k i ≠ 0 := mul_ne_zero (by exact_mod_cast hr) (by exact_mod_cast (S.positive i).ne')
      intro hz
      exact hh (hi.symm.trans (by simp [hz]))
    have ht := S.limit i
    rw [S.vanishes i hn] at ht
    refine ht.congr' ?_
    filter_upwards [C.abs_eq.filter_mono U.line_le] with t ht
    rw [group,ite_eq_left hi]
    exact S.value_eq hi ht
  simp only [group,ite_eq_right hi,zero_mul]
  exact tendsto_const_nhds

theorem product :
    ∀ᶠ t in U.base, S.scaled S.step t * S.scaled (-S.step) t =
      S.scale S.step t.1 * S.scale (-S.step) t.1 := by
  filter_upwards [C.valid] with t ht
  rw [scaled,scaled,mul_mul_mul_comm,← Real.rpow_add (abs_pos.mpr ht),Rat.cast_neg,
    add_neg_cancel,Real.rpow_zero,mul_one]

open Classical in
theorem coeff_power (r : ℚ) (i : J) {t : Line α} (ht : C.τ t = |C.offset t|) :
    S.normed r t.1 i * ↑(S.scaled r t ^ S.k i) = if S.chosen r i then S.value t i else 0 := by
  rw [scaled,mul_pow,Complex.ofReal_mul,← mul_assoc,normed,scale,
    (normalized_spec S.k (S.group r t.1) i (S.positive i)).2,group]
  split
  · exact (S.value_eq ‹_› ht).symm
  simp

end Powers
end Speissegger.Profiles
