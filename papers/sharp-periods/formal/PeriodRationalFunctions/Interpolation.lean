module

public import PeriodRationalFunctions.Rank

@[expose] public section

/-!
# Interpolation equations for pairs of polynomials
-/

namespace SharpPeriods.RationalFunctions

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Coordinate sections of a principal affine space
-/

section fSpace

open scoped Topology Classical
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev V (n : ℕ) := Fin n → ℂ
variable {n : ℕ}
open MvPolynomial

def principal (H : Poly n) := {z : V n | eval z H ≠ 0}

theorem op (H : Poly n) : IsOpen (principal H) := isOpen_ne_fun (continuous_eval H) continuous_const

theorem dense {H : Poly n} (h : H ≠ 0) : Dense (principal H) := by
  refine dense_iff_inter_open.mpr fun U hU ⟨x,hx⟩ => ?_
  by_contra! he
  have hv : (fun z => eval z H) =ᶠ[𝓝 x] (fun _ => 0) :=
    (hU.eventually_mem hx).mono fun z hz => by
      by_contra hh
      have : z ∈ U ∩ principal H := ⟨hz,hh⟩
      rw [he] at this
      exact this
  have hv' := (AnalyticOnNhd.eval_mvPolynomial H).eq_of_eventuallyEq analyticOnNhd_const hv
  exact h (MvPolynomial.funext fun z => by rw [map_zero]; exact congrFun hv' z)

theorem cancel {H : Poly n} (h : H ≠ 0) {U : Set (V n)} (hU : IsOpen U)
    {f g : V n → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z ∈ U, eval z H * f z = eval z H * g z) : EqOn f g U := by
  intro z hz
  by_contra! hh
  have hi := ((hf.continuousAt (hU.mem_nhds hz)).sub
    (hg.continuousAt (hU.mem_nhds hz))).eventually_ne (sub_ne_zero.mpr hh)
  obtain ⟨y,hy,hv,hne⟩ := (dense h).inter_nhds_nonempty (hi.and (hU.eventually_mem hz))
  exact hv (sub_eq_zero.mpr (mul_left_cancel₀ hy (he y hne)))

def Rational (U : Set (V n)) (f : V n → ℂ) : Prop :=
  ∃ p q : Poly n, q ≠ 0 ∧ ∀ z ∈ U, eval z q * f z = eval z p

def line (a b : V n) (t : ℂ) : V n := a + t • b

def OnLines (U : Set (V n)) (f : V n → ℂ) : Prop :=
  ∀ a b, ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∀ t, line a b t ∈ U → q.eval t * f (line a b t) = p.eval t

def sectionAt (H : Poly (n+1)) (t : ℂ) : Poly n := (finSuccEquiv ℂ n H).eval (C t)

theorem ev (H : Poly (n+1)) (t : ℂ) (x : V n) :
    eval (Fin.cons t x) H = eval x (sectionAt H t) := by
  rw [eval_eq_eval_mv_eval',Polynomial.eval_map,sectionAt,← Polynomial.eval₂_at_apply,eval_C]

theorem line_cons (t : ℂ) (a b : V n) (u : ℂ) :
    line (Fin.cons t a) (Fin.cons 0 b) u = Fin.cons t (line a b u) := by
  ext i; cases i using Fin.cases <;> simp [line]

theorem first (x : V n) (u : ℂ) :
    line (Fin.cons 0 x) (Fin.cons 1 0) u = Fin.cons u x := by
  ext i; cases i using Fin.cases <;> simp [line]

theorem continuous_cons (t : ℂ) : Continuous (fun x : V n => (Fin.cons t x : V (n+1))) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases
  · simpa using (continuous_const : Continuous (fun _ : V n => t))
  · simpa using continuous_apply (A := fun _ : Fin n => ℂ) _

theorem OnLines.sectionAt {H : Poly (n+1)} {f : V (n+1) → ℂ}
    (h : OnLines (principal H) f) (t : ℂ) :
    OnLines (principal (sectionAt H t)) (fun x => f (Fin.cons t x)) := by
  intro a b
  obtain ⟨p,q,hq,he⟩ := h (Fin.cons t a) (Fin.cons 0 b)
  simp only [line_cons,principal,mem_ofPred_eq,ev] at he
  exact ⟨p,q,hq,he⟩

end fSpace

/-!
## Interpolation equations for pairs of polynomials
-/

section fMatrix

open scoped Classical
open MvPolynomial
variable {n d : ℕ}

def pack (w : Fin d → Poly n) : Poly (n+1) :=
  (finSuccEquiv ℂ n).symm (∑ i, Polynomial.monomial i.val (w i))

theorem pack_eval (w : Fin d → Poly n) (s : ℂ) :
    sectionAt (pack w) s = ∑ i, w i * C s ^ i.val := by
  simp [sectionAt,pack,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

theorem pack_zero {w : Fin d → Poly n} (h : pack w = 0) : w = 0 := by
  funext j
  have he := congrArg (fun q => (finSuccEquiv ℂ n q).coeff j.val) h
  simpa [pack,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,← Fin.ext_iff] using he

abbrev J (d : ℕ) := Fin d ⊕ Fin d

def constraint (H : Poly (n+1)) (a b : ℂ → Poly n) (d : ℕ) (s : ℂ) : J d → Poly n :=
  Sum.elim (fun i => sectionAt H s * b s * C s ^ i.val)
    (fun i => -(sectionAt H s * a s) * C s ^ i.val)

theorem dot (H : Poly (n+1)) (a b : ℂ → Poly n) (w : J d → Poly n) (s : ℂ) :
    (∑ i, constraint H a b d s i * w i) =
      sectionAt H s * (b s * sectionAt (pack (w ∘ Sum.inl)) s - a s * sectionAt (pack (w ∘ Sum.inr)) s) := by
  rw [Fintype.sum_sum_type,pack_eval,pack_eval,mul_sub,sub_eq_add_neg,← mul_assoc,← mul_assoc,← neg_mul]
  simp only [constraint,Sum.elim_inl,Sum.elim_inr,comp_apply,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

def pair (p q : Polynomial ℂ) (d : ℕ) : J d → ℂ := Sum.elim (fun i => p.coeff i.val) (fun i => q.coeff i.val)

theorem pair_ne {p q : Polynomial ℂ} (hq : q ≠ 0) (hd : q.natDegree < d) : pair p q d ≠ 0 := by
  intro hh
  apply hq
  ext i
  by_cases hi : i < d
  · exact congrFun hh (Sum.inr ⟨i,hi⟩)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem specialize (H : Poly (n+1)) (a b : ℂ → Poly n) (p q : Polynomial ℂ)
    (hp : p.natDegree < d) (hq : q.natDegree < d) (s : ℂ) (y : V n) :
    (∑ i, eval y (constraint H a b d s i) * pair p q d i) =
      eval y (sectionAt H s) * (eval y (b s) * p.eval s - eval y (a s) * q.eval s) := by
  have es (f : Polynomial ℂ) (hf : f.natDegree < d) :
      f.eval s = ∑ i : Fin d, f.coeff i.val * s^i.val := by
    rw [Polynomial.eval_eq_sum_range' hf s,← Fin.sum_univ_eq_sum_range]
  rw [Fintype.sum_sum_type,es p hp,es q hq,mul_sub,sub_eq_add_neg,← mul_assoc,← mul_assoc,← neg_mul]
  simp only [pair,constraint,Sum.elim_inl,Sum.elim_inr,map_mul,map_neg,map_pow,eval_C,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end fMatrix

end
end SharpPeriods.RationalFunctions
