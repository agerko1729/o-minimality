module

public import PeriodFiltrationDegree.Difference

@[expose] public section

/-!
# Degree detects equality in the two opposed filtration bounds
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function
open scoped BigOperators Classical
set_option autoImplicit false
variable {f g h : ℤ → ℤ} {d e : ℤ}


def mirror (c d : ℤ) (f : ℤ → ℤ) (k : ℤ) := d-f (c-1-k)

theorem Ends.mirror (v : Ends f d) (c : ℤ) : Ends (mirror c d f) d := by
  obtain ⟨⟨a,p⟩,b,q⟩ := v
  exact ⟨⟨c-1-b,fun k hk => by rw [FiltrationDegree.mirror,q _ (by omega),sub_self]⟩,
    c-1-a,fun k hk => by rw [FiltrationDegree.mirror,p _ (by omega),sub_zero]⟩

theorem reflect_sum (c : ℤ) (f : ℤ → ℤ) : (∑ᶠ k,f (c-k))=finsum f := finsum_comp_equiv (Equiv.subLeft c)

theorem mirror_diff (c d : ℤ) (f : ℤ → ℤ) (k : ℤ) : delta (mirror c d f) k=delta f (c-k) := by
  rw [delta,mirror,mirror,delta,show c-1-k=c-k-1 by omega,show c-1-(k-1)=c-k by omega]
  omega

theorem mirror_degree (v : Ends f d) (c : ℤ) : degree (mirror c d f)=c*d-degree f := by
  have t (k : ℤ) : (c-k)*delta (mirror c d f) (c-k)=c*delta f k-k*delta f k := by
    rw [mirror_diff,sub_sub_cancel,sub_mul]
  have j := reflect_sum c (fun k => k*delta (mirror c d f) k)
  change (∑ᶠ k,(c-k)*delta (mirror c d f) (c-k))=degree (mirror c d f) at j
  rw [←j]
  simp_rw [t]
  rw [finsum_sub_distrib (v.diff.mul (fun _ => c)).finite (v.diff.mul (fun k => k)).finite,←mul_finsum, v.mass]
  rfl

theorem opposed (u : Ends f d) (v : Ends g d) (c : ℤ) (w : ∀ k,f k+g (c-1-k)≤d) :
    c*d≤degree f+degree g ∧ (degree f+degree g≤c*d → ∀ k,f k+g (c-1-k)=d) := by
  have j := compare u (v.mirror c) (fun k => le_sub_iff_add_le.mpr (w k))
  rw [mirror_degree v] at j
  exact ⟨by omega,fun t k => eq_sub_iff_add_eq.mp (congrFun (j.2 (by omega)) k)⟩

theorem exact_degree (v : Ends g d) (c : ℤ) (w : ∀ k,f k+g (c-1-k)=d) :
    degree f+degree g=c*d := by
  have q : f=mirror c d g := funext fun k => eq_sub_iff_add_eq.mpr (w k)
  rw [q,mirror_degree v,sub_add_cancel]


end SharpPeriods.FiltrationDegree
