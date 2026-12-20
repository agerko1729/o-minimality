module

public import PeriodHodgeCoordinates.Detection

@[expose] public section

/-!
# Taylor polynomials of several complex variables as regular sections
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions
variable {n : ℕ}

open MvPolynomial (eval C X)
variable {k : ℕ}

theorem diagonal (L : ContinuousMultilinearMap ℂ (fun _ : Fin k => V n) ℂ) :
    ∃ p : Poly n,∀ y,eval y p = L (fun _ => y) := by
  let E := Pi.basisFun ℂ (Fin n)
  let p : Poly n := ∑ f : Fin k → Fin n,(∏ i,X (f i)) * C (L (fun i => E (f i)))
  refine ⟨p,fun y => ?_⟩
  have he : (fun _ : Fin k => y) = (fun _ => ∑ j,y j • E j) :=
    funext fun _ => (E.sum_repr y).symm
  rw [he,L.map_sum]
  simp only [p,map_sum,map_mul,map_prod,MvPolynomial.eval_X,MvPolynomial.eval_C,
    ContinuousMultilinearMap.map_smul_univ,smul_eq_mul]

theorem expansion {f : V n → ℂ} {x : V n} (h : AnalyticAt ℂ f x) (k : ℕ) :
    ∃ p : Poly n,Jet k (fun y => f (x+y) - eval y p) := by
  obtain ⟨L,hL⟩ := h
  choose p hp using fun j => diagonal (L j)
  refine ⟨∑ j ∈ Finset.range k,p j,?_⟩
  simp only [map_sum,hp]
  exact hL.isBigO_sub_partialSum_pow k

end SharpPeriods.HodgeCoordinates
