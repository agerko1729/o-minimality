module

public import PeriodRationalFunctions.Interpolation

@[expose] public section

/-!
# Separate rationality on affine lines implies joint rationality
-/

namespace SharpPeriods.RationalFunctions

open Set Function Filter

set_option autoImplicit false

noncomputable section

open scoped Classical
open MvPolynomial
variable {n : ℕ} {H : Poly (n+1)} {f : V (n+1) → ℂ}

theorem dependent (a b : ℂ → Poly n)
    (he : ∀ s y, y ∈ principal (sectionAt H s) → eval y (b s) * f (Fin.cons s y) = eval y (a s))
    (h : OnLines (principal H) f) : ∃ d, Rank.hull (constraint H a b d) ≠ ⊤ := by
  by_contra! hd
  choose T hT hfull using fun d => Rank.full _ (hd d)
  obtain ⟨y,hy⟩ := (dense_iInter_of_isOpen (fun d => op (T d)) (fun d => dense (hT d))).nonempty
  obtain ⟨p,q,hq,hv⟩ := h (Fin.cons 0 y) (Fin.cons 1 0)
  simp only [first,principal,mem_ofPred_eq,ev] at hv
  let d := p.natDegree + q.natDegree + 1
  have hp' : p.natDegree < d := by omega
  have hq' : q.natDegree < d := by omega
  refine pair_ne hq hq' (hfull d (eval y) (mem_iInter.mp hy d) (pair p q d) (fun s => ?_))
  rw [specialize H a b p q hp' hq']
  by_cases hs : eval y (sectionAt H s) = 0
  · rw [hs,zero_mul]
  rw [← hv s hs,← he s y hs]
  ring

theorem cont_section (hf : ContinuousOn f (principal H)) (s : ℂ) :
    ContinuousOn (fun y => f (Fin.cons s y)) (principal (sectionAt H s)) :=
  hf.comp (continuous_cons s).continuousOn (fun _ hy => by change MvPolynomial.eval _ _ ≠ 0; rw [ev]; exact hy)

theorem glue (hH : H ≠ 0) (hf : ContinuousOn f (principal H)) (hl : OnLines (principal H) f)
    (h : ∀ s, Rational (principal (sectionAt H s)) (fun y => f (Fin.cons s y))) :
    Rational (principal H) f := by
  choose a b hb he using h
  obtain ⟨d,hd⟩ := dependent a b he hl
  obtain ⟨w,hw,hv⟩ := Rank.null _ hd
  let p := pack (w ∘ Sum.inl)
  let q := pack (w ∘ Sum.inr)
  have evs (s) : EqOn (fun y => eval y (sectionAt q s) * f (Fin.cons s y))
      (fun y => eval y (sectionAt p s)) (principal (sectionAt H s)) := by
    apply cancel (hb s) (op _) ((continuous_eval _).continuousOn.mul (cont_section hf s)) (continuous_eval _).continuousOn
    intro y hy
    have hi := hv s
    rw [dot] at hi
    have hj := congrArg (MvPolynomial.eval y) hi
    rw [map_mul,map_zero] at hj
    have hk := (mul_eq_zero.mp hj).resolve_left hy
    rw [map_sub,map_mul,map_mul,sub_eq_zero,← he s y hy] at hk
    change eval y (b s) * eval y (sectionAt p s) =
      eval y (b s) * f (Fin.cons s y) * eval y (sectionAt q s) at hk
    rw [hk,Pi.mul_apply]; ring
  have e (x) (hx : x ∈ principal H) : eval x q * f x = eval x p := by
    rw [← Fin.cons_self_tail x,ev,ev]
    exact evs _ (by change MvPolynomial.eval _ _ ≠ 0; rw [← ev,Fin.cons_self_tail]; exact hx)
  refine ⟨p,q,?_,e⟩
  intro hq
  have hp : H * p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero]
    by_cases hx : eval x H = 0
    · rw [hx,zero_mul]
    rw [← e x hx,hq,map_zero,zero_mul,mul_zero]
  apply hw
  funext i
  cases i with
  | inl i => exact congrFun (pack_zero ((mul_eq_zero.mp hp).resolve_left hH)) i
  | inr i => exact congrFun (pack_zero hq) i

theorem separate (n : ℕ) (g : Poly n) (u : V n → ℂ) (hc : ContinuousOn u (principal g))
    (hl : OnLines (principal g) u) : Rational (principal g) u := by
  induction n with
  | zero => exact ⟨C (u 0),1,one_ne_zero,fun x _ => by rw [map_one,one_mul,eval_C,Subsingleton.elim x 0]⟩
  | succ n ih =>
    by_cases hg : g = 0
    · exact ⟨0,1,one_ne_zero,fun _ hx => (hx (by rw [hg,map_zero])).elim⟩
    exact glue hg hc hl (fun t => ih _ _ (cont_section hc t) (hl.sectionAt t))

end
end SharpPeriods.RationalFunctions
