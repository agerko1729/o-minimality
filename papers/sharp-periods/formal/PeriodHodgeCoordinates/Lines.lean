module

public import PeriodHodgeCoordinates.Sample

@[expose] public section

/-!
# Generic rationality without joint continuity at poles
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions
variable {n : ℕ}
open MvPolynomial (eval)
variable {f : V (n+1) → ℂ} (a b : ℂ → Poly n) (h : OnLines univ f)

include h in
theorem glue (hh : ∀ s : ℂ,Fraction (fun y => f (Fin.cons s y))) : Fraction f := by
  choose a b hb he using hh
  have hu : ∀ᶠ y in generic n,Tested (f := f) a b y :=
    common n _ fun s : ℕ => (principal_eval n _ (hb s)).and (he s)
  obtain ⟨d,hd⟩ := dependent a b h hu
  obtain ⟨w,hw,hv⟩ := Rank.null _ hd
  let p := pack (w ∘ Sum.inl)
  let q := pack (w ∘ Sum.inr)
  have e : ∀ᶠ x in generic (n+1),eval x q * f x = eval x p := by
    apply succ.mpr
    filter_upwards [hu] with y hy
    let c := fun r => slice r (Fin.cons 0 y) (Fin.cons 1 0)
    have hc (r) (s) : (c r).eval s = eval (Fin.cons s y) r := by rw [show c r = _ from rfl,slice_eval,first]
    obtain ⟨t,u,hn,ht⟩ := h (Fin.cons 0 y) (Fin.cons 1 0)
    simp only [first,mem_univ,true_implies] at ht
    have hs (s : ℕ) : (c q).eval (s : ℂ) * f (Fin.cons (s : ℂ) y) = (c p).eval (s : ℂ) := by
      rw [hc,hc]
      exact interpolate a b w hv hy s
    simpa only [hc] using extends_line hn ht hs
  refine ⟨p,q,?_,e⟩
  intro hq
  have hp : p = 0 := by
    by_contra hn
    obtain ⟨x,hx,hy⟩ := (e.and (principal_eval _ _ hn)).exists
    apply hy
    rw [← hx,hq,map_zero,zero_mul]
  apply hw
  funext i
  cases i with
  | inl j => exact congrFun (pack_zero hp) j
  | inr j => exact congrFun (pack_zero hq) j

theorem separate (k : ℕ) (u : V k → ℂ) (hl : OnLines univ u) : Fraction u := by
  induction k with
  | zero =>
    refine ⟨MvPolynomial.C (u 0),1,one_ne_zero,Eventually.of_forall fun x => ?_⟩
    rw [map_one,one_mul,MvPolynomial.eval_C,Subsingleton.elim x 0]
  | succ n ih =>
    apply glue hl
    intro s
    apply ih
    intro v w
    obtain ⟨p,q,hq,hv⟩ := hl (Fin.cons s v) (Fin.cons 0 w)
    simp only [line_cons] at hv
    exact ⟨p,q,hq,fun t _ => hv t trivial⟩

end SharpPeriods.HodgeCoordinates
