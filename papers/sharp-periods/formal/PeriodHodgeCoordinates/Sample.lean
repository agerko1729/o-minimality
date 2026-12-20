module

public import PeriodHodgeCoordinates.Threshold

@[expose] public section

/-!
# Polynomial interpolation on a countable set of slices
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions
variable {n : ℕ}
open MvPolynomial (eval)
variable {f : V (n+1) → ℂ} (a b : ℂ → Poly n) (h : OnLines univ f)

abbrev sample (d : ℕ) (s : ℕ) := constraint 1 a b d (s : ℂ)

def Tested (y : V n) := ∀ s : ℕ, eval y (b s) ≠ 0 ∧
    eval y (b s) * f (Fin.cons (s : ℂ) y) = eval y (a s)

include h in
theorem dependent (he : ∀ᶠ y in generic n,Tested (f := f) a b y) :
    ∃ d,Rank.hull (sample a b d) ≠ ⊤ := by
  by_contra! hd
  choose T hT hfull using fun d => Rank.full _ (hd d)
  obtain ⟨y,hy,hs⟩ := (he.and (common n _ (fun d => principal_eval n _ (hT d)))).exists
  obtain ⟨p,q,hq,hv⟩ := h (Fin.cons 0 y) (Fin.cons 1 0)
  simp only [first,mem_univ,true_implies] at hv
  let d := p.natDegree + q.natDegree + 1
  have hp' : p.natDegree < d := by omega
  have hq' : q.natDegree < d := by omega
  refine pair_ne hq hq' (hfull d (eval y) (hs d) (pair p q d) (fun s => ?_))
  rw [sample,specialize 1 a b p q hp' hq',← hv,← (hy s).2]
  ring

theorem interpolate {d : ℕ} (w : J d → Poly n) (hw : ∀ s : ℕ,∑ i,sample a b d s i * w i = 0)
    {y : V n} (hy : Tested (f := f) a b y) (s : ℕ) :
    eval (Fin.cons (s : ℂ) y) (pack (w ∘ Sum.inr)) * f (Fin.cons (s : ℂ) y) =
      eval (Fin.cons (s : ℂ) y) (pack (w ∘ Sum.inl)) := by
  have e := hw s
  rw [sample,dot] at e
  have hk := congrArg (MvPolynomial.eval y) e
  rw [map_mul,← ev,map_one,one_mul,map_sub,map_mul,map_mul,map_zero,sub_eq_zero,← (hy s).2] at hk
  rw [ev,ev]
  apply mul_left_cancel₀ (hy s).1
  rw [hk]
  ring

end SharpPeriods.HodgeCoordinates
