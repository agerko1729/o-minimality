module

public import PeriodApparentMeromorphic.Germs
public import PeriodSmoothBase.Equations

@[expose] public section

/-!
# Polynomial variations of meromorphic germs have uniformly bounded poles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function Variation.SmoothBase
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A uniform bound on the pole along the divisor cut out by the first coordinate. -/
def Pole (f : ℂ × V → ℂ) := ∀ᶠ n : ℕ in atTop, AnalyticAt ℂ (fun x => x.1^n*f x) 0

namespace Pole

variable {f g : ℂ × V → ℂ}

theorem of (h : AnalyticAt ℂ f 0) : Pole f :=
  .of_forall fun n => (analyticAt_fst.fun_pow n).fun_mul h

theorem meromorphic {p : ℂ → ℂ} (h : MeromorphicAt p 0) : Pole (fun x : ℂ × V => p x.1) :=
  (ApparentMeromorphic.powers analyticAt_id rfl h).mono fun _ hp => hp.comp (x := (0:ℂ × V)) (f := Prod.fst) analyticAt_fst

theorem add (h : Pole f) (g' : Pole g) : Pole (fun x => f x+g x) := by
  filter_upwards [h,g'] with n hf hg
  simpa only [mul_add] using hf.fun_add hg

theorem mul (h : Pole f) (g' : Pole g) : Pole (fun x => f x*g x) := by
  obtain ⟨i,hi⟩ := h.exists
  obtain ⟨j,hj⟩ := eventually_atTop.mp g'
  filter_upwards [eventually_ge_atTop (i+j)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
  exact (hi.fun_mul (hj k (by omega))).congr (.of_forall fun x => by dsimp; rw [pow_add]; ring)

theorem sum {ι : Type} (s : Finset ι) {p : ι → ℂ × V → ℂ} (h : ∀ i ∈ s, Pole (p i)) :
    Pole (fun x => ∑ i ∈ s, p i x) := by
  classical
  filter_upwards [eventually_all.mpr (fun i : s => h i i.property)] with n hh
  simp only [Finset.mul_sum]
  exact Finset.analyticAt_fun_sum _ fun i hi => hh ⟨i,hi⟩

end Pole

abbrev Vec (m : ℕ) := Fin m → ℂ
abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℂ

variable {m : ℕ} {a b : ℂ × V → Vec m} {u : ℂ × V → ℂ}
  (ha : ∀ i, Pole (fun z => a z i)) (hb : ∀ i, Pole (fun z => b z i)) (hu : Pole u)
  (p : Poly m)

open MvPolynomial

include ha in
theorem evaluation : Pole (fun z => MvPolynomial.eval (a z) p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simpa only [eval_C] using Pole.of (f := fun _ : ℂ × V => x) analyticAt_const
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | mul_X p i hp => simpa only [eval_mul,eval_X] using hp.mul (ha i)

include ha hb in
theorem linear_term : Pole (fun z => rate (a z) (b z) p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simpa only [rate_C] using Pole.of (f := fun _ : ℂ × V => 0) analyticAt_const
  | add p q hp hq => simpa only [rate_add] using hp.add hq
  | mul_X p i hp =>
    simp only [rate_mul,rate_X]
    exact ((evaluation ha p).mul (hb i)).add ((evaluation ha (X i)).mul hp)

include ha hb hu in
theorem taylor : ∃ r : ℂ × V → ℂ, Pole r ∧ ∀ z,
    MvPolynomial.eval (a z + u z • b z) p = MvPolynomial.eval (a z) p + u z * rate (a z) (b z) p + (u z)^2 * r z := by
  induction p using MvPolynomial.induction_on with
  | C x => exact ⟨fun _ => 0,Pole.of analyticAt_const,fun z => by simp [rate_C]⟩
  | add p q hp hq =>
    obtain ⟨r,hr,he⟩ := hp
    obtain ⟨s,hs,hf⟩ := hq
    refine ⟨fun z => r z + s z,hr.add hs,fun z => ?_⟩
    rw [eval_add,he,hf,rate_add,eval_add]
    ring
  | mul_X p i hp =>
    obtain ⟨r,hr,he⟩ := hp
    refine ⟨fun z => r z*(a z i + u z*b z i) + rate (a z) (b z) p * b z i,
      (hr.mul ((ha i).add (hu.mul (hb i)))).add ((linear_term ha hb p).mul (hb i)),fun z => ?_⟩
    rw [eval_mul,eval_mul,eval_X,eval_X,he,rate_mul,rate_X]
    change _ * (a z i + u z*b z i) = _ + _ * (MvPolynomial.eval (a z) p * _ + MvPolynomial.eval (a z) (X i) * _) + _
    rw [eval_X]
    ring

end SharpPeriods.RelativeBetti.DiscMonodromy
