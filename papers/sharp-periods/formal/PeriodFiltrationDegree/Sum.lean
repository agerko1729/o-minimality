module

public import PeriodFiltrationDegree.Difference

@[expose] public section

/-!
# Degrees add along finite filtrations
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function
open scoped BigOperators Classical
set_option autoImplicit false
variable {f g h : ℤ → ℤ} {d e : ℤ}


theorem Ends.add (v : Ends f d) (w : Ends g e) : Ends (fun k => f k+g k) (d+e) := by
  obtain ⟨⟨a,p⟩,b,q⟩ := v
  obtain ⟨⟨u,j⟩,t,l⟩ := w
  exact ⟨⟨min a u,fun k hk => by dsimp;rw [p _ (by omega),j _ (by omega),add_zero]⟩,
    max b t,fun k hk => by dsimp;rw [q _ (by omega),l _ (by omega)]⟩

theorem degree_add (v : Ends f d) (w : Ends g e) : degree (fun k => f k+g k)=degree f+degree g := by
  have h' := degree_sub (v.add w) w
  simp only [add_sub_cancel_right] at h'
  exact (eq_sub_iff_add_eq.mp h').symm

theorem zero : Ends (fun _ => 0) 0 := ⟨⟨0,fun _ _ => rfl⟩,0,fun _ _ => rfl⟩

theorem degree_zero : degree (fun _ => 0)=0 := by simp [degree,delta]

theorem sum {ι : Type} (s : Finset ι) (r : ι → ℤ → ℤ) (d' : ι → ℤ) (q : ∀ i,Ends (r i) (d' i)) :
    Ends (fun k => ∑ i ∈ s,r i k) (∑ i ∈ s,d' i) ∧
    degree (fun k => ∑ i ∈ s,r i k)=∑ i ∈ s,degree (r i) := by
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using And.intro zero degree_zero
  | insert i s t ih =>
    simp only [Finset.sum_insert t]
    exact ⟨(q i).add ih.1,(degree_add (q i) ih.1).trans (by rw [ih.2])⟩

theorem exchange {ι : Type} (s : Finset ι) (r : ι → ℤ → ℤ) (q : ∀ i,Ends (r i) 0) :
    (∑ᶠ k,∑ i ∈ s,r i k)=∑ i ∈ s,finsum (r i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s t ih =>
    simp only [Finset.sum_insert t]
    have p : Ends (fun k => ∑ i ∈ s,r i k) 0 := by simpa only [Finset.sum_const_zero] using (sum s r _ q).1
    rw [finsum_add_distrib (q i).finite p.finite,ih]

theorem sum_strict {ι : Type} (s : Finset ι) (a b : ι → ℤ)
    (p : ∀ i∈s,a i≤b i) (q : ∑ i∈s,b i≤∑ i∈s,a i) (i : ι) (v : i∈s) : a i=b i := by
  apply le_antisymm (p i v)
  by_contra! t
  exact (not_lt_of_ge q) (Finset.sum_lt_sum p ⟨i,v,t⟩)


end SharpPeriods.FiltrationDegree
