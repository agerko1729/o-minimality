module

public import Hilbert16.Interior.Probe
public import Hilbert16.Interior.Division

@[expose] public section

/-!
# Finite Taylor data even at a vanishing specialization

The Taylor tails themselves generate a Noetherian ideal. Express a
late tail as a linear combination of earlier ones and use the Taylor
divisions again to solve for the late tail. The divisor at the base
point is one.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Speissegger.Prepare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E} {f : E × ℝ → ℝ}

theorem divideLast (hf : AnalyticAt ℝ f (a,0)) :
    ∃ g : E × ℝ → ℝ, AnalyticAt ℝ g (a,0) ∧
      ∀ᶠ z in 𝓝 (a,0), f z = f (z.1,0) + z.2 * g z := by
  obtain ⟨b,g,_,hg,he⟩ := Hilbert16.Weierstrass.divide
    (m := 1) (c := fun _ => 0) analyticAt_const rfl hf
  have hh : ∀ᶠ z in 𝓝 (a,0), f z = z.2 * g z + b z.1 0 := by
    simpa [Hilbert16.Weierstrass.distinguished, Hilbert16.Weierstrass.tailPoly] using he
  have ht : Tendsto (fun z : E × ℝ => (z.1,(0:ℝ))) (𝓝 (a,0)) (𝓝 (a,0)) :=
    continuousAt_fst.prodMk continuousAt_const
  refine ⟨g,hg,?_⟩
  filter_upwards [hh,ht.eventually hh] with z h₁ h₂
  simp only [zero_mul,zero_add] at h₂
  rw [h₁,h₂,add_comm]

structure Tails (a : E) (f : E × ℝ → ℝ) where
  g : ℕ → E × ℝ → ℝ
  initial : g 0 = f
  analytic : ∀ i, AnalyticAt ℝ (g i) (a,0)
  step : ∀ i, ∀ᶠ z in 𝓝 (a,0), g i z = g i (z.1,0) + z.2 * g (i+1) z

theorem tails (hf : AnalyticAt ℝ f (a,0)) : Nonempty (Tails a f) := by
  let A := {g : E × ℝ → ℝ // AnalyticAt ℝ g (a,0)}
  let next (g : A) : A := ⟨(divideLast g.2).choose, (divideLast g.2).choose_spec.1⟩
  let h : ℕ → A := Nat.rec ⟨f,hf⟩ (fun _ g => next g)
  exact ⟨⟨fun i => (h i).1,rfl,fun i => (h i).2,fun i => (divideLast (h i).2).choose_spec.2⟩⟩

namespace Tails
variable (T : Tails a f)

def part (i : ℕ) {n : ℕ} (j : Fin n) (z : E × ℝ) : ℝ :=
  if i ≤ j.val then z.2^(j.val-i) else 0

theorem part_analytic (i : ℕ) {n : ℕ} (j : Fin n) :
    AnalyticAt ℝ (part i j) (a,0) := by
  unfold part
  split
  · exact analyticAt_snd.pow _
  · exact analyticAt_const

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem part_step {n : ℕ} (i j : Fin n) (z : E × ℝ) :
    part i.val j z = (if j = i then 1 else 0) + z.2 * part (i.val+1) j z := by
  by_cases h : j = i
  · subst j; simp [part]
  by_cases hl : i.val ≤ j.val
  · have hl' : i.val+1 ≤ j.val := by omega
    simp only [part, ite_eq_left hl, ite_eq_left hl', ite_eq_right h,zero_add]
    rw [show j.val-i.val = (j.val-(i.val+1))+1 by omega, pow_succ']
  · simp [part,hl,show ¬ i.val+1 ≤ j.val by omega,h]

theorem expand (n i : ℕ) (hi : i ≤ n) :
    ∀ᶠ z in 𝓝 (a,0), T.g i z =
      (∑ j : Fin n, part i j z * T.g j.val (z.1,0)) + z.2^(n-i) * T.g n z := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have he (j : Fin n) : ¬ n ≤ j.val := Nat.not_le.mpr j.isLt
    exact .of_forall fun z => by simp [part,he]
  | of_succ i hi ih =>
    let k : Fin n := ⟨i,hi⟩
    filter_upwards [T.step i, ih] with z hs hh
    have hp (j : Fin n) : part i j z =
        (if j = k then 1 else 0) + z.2 * part (i+1) j z := part_step k j z
    simp_rw [hp,add_mul,mul_assoc]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [hs,hh,show n-i=(n-(i+1))+1 by omega,pow_succ']
    change _ = T.g i (z.1,0) + _ + _
    ring

theorem stabilize [FiniteDimensional ℝ E] :
    ∃ n : ℕ, 0 < n ∧ ∃ H : Fin n → E × ℝ → ℝ, (∀ j, AnalyticAt ℝ (H j) (a,0)) ∧
      ∀ᶠ z in 𝓝 (a,0), T.g n z = ∑ j : Fin n, H j z * T.g j.val (z.1,0) := by
  classical
  obtain ⟨S,hs,hS⟩ := Hilbert16.Probe.finite_generators T.analytic 0
  let n := S.sup id + 1
  have hn (i : ↥S) : i.val < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  obtain ⟨c,hc,he⟩ := hS n
  let d (z : E × ℝ) := 1 - ∑ i : ↥S, c i z * z.2^(n-i.val)
  have hd : AnalyticAt ℝ d (a,0) := analyticAt_const.sub
    (Finset.univ.analyticAt_fun_sum fun i _ => (hc i).mul (analyticAt_snd.pow _))
  have h0 : d (a,0) ≠ 0 := by
    have h (i : ↥S) : n-i.val ≠ 0 := (Nat.sub_pos_of_lt (hn i)).ne'
    simp [d,h]
  let b (j : Fin n) (z : E × ℝ) := ∑ i : ↥S, c i z * part i.val j z
  have hb (j : Fin n) : AnalyticAt ℝ (b j) (a,0) :=
    Finset.univ.analyticAt_fun_sum fun i _ => (hc i).mul (part_analytic _ _)
  refine ⟨n, Nat.succ_pos _, fun j z => b j z / d z, fun j => (hb j).div hd h0, ?_⟩
  filter_upwards [he,hd.continuousAt.eventually_ne h0,
    eventually_all.mpr (fun i : ↥S => T.expand n i.val (hn i).le)] with z hh hz hf
  change T.g n z = ∑ i : ↥S, c i z * T.g i.val z at hh
  have he' : T.g n z = (∑ j, b j z * T.g j.val (z.1,0)) + (1-d z) * T.g n z := by
    nth_rw 1 [hh]
    simp only [hf,mul_add,Finset.sum_add_distrib,b,d,sub_sub_cancel,Finset.mul_sum,
      Finset.sum_mul,← mul_assoc]
    rw [Finset.sum_comm]
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  apply (eq_div_iff hz).mpr
  linarith

end Tails

structure FiniteTaylor (a : E) (f : E × ℝ → ℝ) where
  n : ℕ
  positive : 0 < n
  coeff : E → Fin n → ℝ
  coeffAnalytic : AnalyticAt ℝ coeff a
  tail : Fin n → E × ℝ → ℝ
  analytic : ∀ j, AnalyticAt ℝ (tail j) (a,0)
  identity : ∀ᶠ z in 𝓝 (a,0),
    f z = ∑ j : Fin n, coeff z.1 j * (z.2^j.val + z.2^n * tail j z)

theorem finiteTaylor [FiniteDimensional ℝ E] (hf : AnalyticAt ℝ f (a,0)) :
    Nonempty (FiniteTaylor a f) := by
  obtain ⟨T⟩ := tails hf
  obtain ⟨n,hn,H,hH,he⟩ := T.stabilize
  refine ⟨⟨n,hn,fun p j => T.g j.val (p,0),?_,H,hH,?_⟩⟩
  · exact AnalyticAt.pi fun i =>
      (T.analytic i.val).comp (f := fun p : E => (p,(0:ℝ))) (analyticAt_id.prod analyticAt_const)
  filter_upwards [T.expand n 0 (Nat.zero_le _),he] with z hz hh
  simp only [T.initial,Tails.part,Nat.zero_le,ite_true,Nat.sub_zero,hh,Finset.mul_sum,
    ← Finset.sum_add_distrib] at hz
  rw [hz]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Speissegger.Prepare
