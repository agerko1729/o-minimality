module

public import PeriodFiltrationDegree.Sum
public import PeriodFiltrationDegree.Center

@[expose] public section

/-!
# Comparing the moments of an array with Lefschetz injections
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function
open scoped BigOperators Classical
set_option autoImplicit false
variable {f g h : ℤ → ℤ} {d e : ℤ}


def defect (r : ℤ → ℤ → ℤ) (i k : ℤ) := (i-k)*delta (r k) i

variable {r : ℤ → ℤ → ℤ} {s : Finset ℤ} (a : ∀ k,Ends (r k) (f k))

include a in
theorem row (k : ℤ) :
    (∑ᶠ i,defect r i k)=degree (r k)-k*f k := by
  have j := a k
  simp_rw [defect,sub_mul]
  rw [finsum_sub_distrib (j.diff.mul (fun i => i)).finite (j.diff.mul (fun _ => k)).finite,←mul_finsum,j.mass]
  rfl

theorem supported (s : Finset ℤ) (q : ∀ k,k∉s → f k=0) : Ends f 0 := by
  obtain ⟨u,hu⟩ := s.finite_toSet.bddBelow
  obtain ⟨v,hv⟩ := s.finite_toSet.bddAbove
  exact ⟨⟨u-1,fun k t => q k (fun m => by have := hu m;omega)⟩,
    v+1,fun k t => q k (fun m => by have := hv m;omega)⟩

theorem collapse (s : Finset ℤ) (q : ∀ k,k∉s → f k=0) : finsum f=∑ k∈s,f k :=
  finsum_eq_sum_of_support_subset f (fun k hk => by by_contra e';exact hk (q k e'))

variable (b : ∀ k,k∉s → ∀ i,r k i=0)
include a b in
theorem columns (v : ∀ i (t:ℕ),delta (r (i+t)) i≤delta (r (i-t)) i) :
    (∑ k∈s,k*f k)≤∑ k∈s,degree (r k) ∧
    ((∑ k∈s,degree (r k))≤∑ k∈s,k*f k → ∀ i (t:ℕ),delta (r (i+t)) i=delta (r (i-t)) i) := by
  have j (i k) (e' : k∉s) : delta (r k) i=0 := by rw [delta,b k e',b k e',sub_self]
  let z := fun i => ∑ k∈s,defect r i k
  have p (i) : 0≤z i ∧ (z i≤0 → ∀ t:ℕ,delta (r (i+t)) i=delta (r (i-t)) i) := by
    have h' := center (supported s (j i)) i (v i)
    have g' : finsum (defect r i)=z i := collapse s (fun k hk => by rw [defect,j i k hk,mul_zero])
    exact g' ▸ h'
  have m (k) : Ends (fun i => defect r i k) 0 := (a k).diff.mul (fun i => i-k)
  have g' : Ends z 0 := by simpa only [Finset.sum_const_zero] using (sum s _ _ m).1
  have w : finsum z=(∑ k∈s,degree (r k))-(∑ k∈s,k*f k) := by
    unfold z
    rw [exchange s _ m]
    simp_rw [row a]
    rw [Finset.sum_sub_distrib]
  have h' : 0≤finsum z := finsum_nonneg fun i => (p i).1
  exact ⟨by omega,fun u i => (p i).2 (le_of_eq (g'.strict (fun k => (p k).1) (by omega) i))⟩


end SharpPeriods.FiltrationDegree
