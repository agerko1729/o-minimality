module

public import PeriodFiltrationDegree.Rank

@[expose] public section

/-!
# Summation by parts and strict decrease of filtration degree
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function
open scoped BigOperators Classical
set_option autoImplicit false
variable {f g h : ℤ → ℤ} {d e : ℤ}


theorem delta_sub (f g : ℤ → ℤ) (k : ℤ) :
    delta (fun i => f i-g i) k=delta f k-delta g k := by simp only [delta];omega

theorem degree_sub (u : Ends f d) (v : Ends g e) :
    degree (fun i => f i-g i)=degree f-degree g := by
  unfold degree
  simp_rw [delta_sub,mul_sub]
  exact finsum_sub_distrib (u.diff.mul id).finite (v.diff.mul id).finite

theorem previous_sum (f : ℤ → ℤ) : (∑ᶠ k,f (k-1))=finsum f := finsum_comp_equiv (Equiv.subRight 1)

theorem Ends.cancel (u : Ends f 0) : finsum (delta f)=0 := by
  unfold delta
  rw [finsum_sub_distrib u.finite u.previous.finite,previous_sum,sub_self]

theorem Ends.parts (u : Ends f 0) : degree f= -finsum f := by
  let g : ℤ → ℤ := fun k => k*f k
  have q : Ends g 0 := u.mul id
  have e' (k) : k*delta f k=delta g k-f (k-1) := by simp only [delta,g];ring
  unfold degree
  simp_rw [e']
  rw [finsum_sub_distrib q.diff.finite u.previous.finite,q.cancel,previous_sum,zero_sub]

theorem compare (u : Ends f d) (v : Ends g d) (q : ∀ k,f k≤g k) :
    degree g≤degree f ∧ (degree f≤degree g → f=g) := by
  have h' : Ends (fun k => g k-f k) 0 := by simpa only [sub_self] using v.sub u
  have p := h'.parts
  rw [degree_sub v u] at p
  have m (k) : 0≤g k-f k := sub_nonneg.mpr (q k)
  have j := finsum_nonneg m
  refine ⟨by omega,fun w => funext fun k => ?_⟩
  exact (sub_eq_zero.mp (h'.strict m (by omega) k)).symm

theorem Ends.mass (u : Ends f d) : finsum (delta f)=d := by
  let t : ℤ → ℤ := fun k => if k<0 then 0 else d
  have v : Ends t d := ⟨⟨-1,fun k hk => ite_eq_left (by omega)⟩,0,fun k hk => ite_eq_right (by omega)⟩
  have h' : Ends (fun k => f k-t k) 0 := by simpa only [sub_self] using u.sub v
  have q := h'.cancel
  rw [show delta (fun k => f k-t k)=(fun k => delta f k-delta t k) from funext (delta_sub f t),
    finsum_sub_distrib u.diff.finite v.diff.finite] at q
  have p : finsum (delta t)=d := by
    rw [finsum_eq_single _ 0 (by intro x h;dsimp [delta,t];split_ifs <;> omega)]
    simp [delta,t]
  exact (sub_eq_zero.mp q).trans p


end SharpPeriods.FiltrationDegree
