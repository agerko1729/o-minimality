module

public import PeriodFiltrationDegree.Reflection

@[expose] public section

/-!
# One-sided Lefschetz inequalities bound the mean weight
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function
open scoped BigOperators Classical
set_option autoImplicit false
variable {f g h : ℤ → ℤ} {d e : ℤ}


theorem center (u : Ends f 0) (c : ℤ) (w : ∀ r:ℕ,f (c+r)≤f (c-r)) :
    0≤(∑ᶠ i,(c-i)*f i) ∧ ((∑ᶠ i,(c-i)*f i)≤0 → ∀ r:ℕ,f (c+r)=f (c-r)) := by
  let a := fun i => (c-i)*f i
  have a' := u.mul (fun i => c-i)
  let b := fun i => -a (2*c-i)
  have b' : Ends b 0 := by
    convert a'.mirror (2*c+1) using 1
    ext i
    simp [b,a,mirror]
  let x := fun i => a i-b i
  have x' : Ends x 0 := a'.sub b'
  have val (i) : x i=(c-i)*(f i-f (2*c-i)) := by simp only [x,a,b];ring
  have d' (i) : 0≤x i := by
    rw [val]
    rcases le_total i c with p|p
    · have j := w (c-i).toNat
      rw [show c+↑(c-i).toNat=2*c-i by omega,show c-↑(c-i).toNat=i by omega] at j
      exact mul_nonneg (by omega) (by omega)
    have j := w (i-c).toNat
    rw [show c+↑(i-c).toNat=i by omega,show c-↑(i-c).toNat=2*c-i by omega] at j
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have e' : finsum x=finsum a+finsum a := by
    change (∑ᶠ i,(a i-b i))=_
    rw [finsum_sub_distrib (show Ends a 0 from a').finite b'.finite]
    unfold b
    rw [finsum_neg_distrib,reflect_sum,sub_neg_eq_add]
  have t : 0≤finsum x := finsum_nonneg d'
  change 0≤finsum a ∧ (finsum a≤0 → _)
  refine ⟨by omega,fun v r => ?_⟩
  have j := x'.strict d' (by omega) (c+r)
  rw [val,show 2*c-(c+(r:ℤ))=c-r by omega,mul_eq_zero] at j
  rcases j with j|j
  · rw [show c+(r:ℤ)=c-r by omega]
  exact sub_eq_zero.mp j


end SharpPeriods.FiltrationDegree
