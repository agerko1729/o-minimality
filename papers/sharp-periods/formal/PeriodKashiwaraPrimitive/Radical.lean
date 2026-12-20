module

public import PeriodKashiwaraPrimitive.Lefschetz

@[expose] public section

/-!
# Nondegeneracy on a graded quotient from orthogonality and positivity of each type
-/

noncomputable section

namespace SharpPeriods.KashiwaraPrimitive

open Function Set Module
open MixedSubobjects (System Maps ofMixed)
open DeligneGeometry (Mixed)
open scoped Classical ComplexOrder
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V)
  (c : ℤ) (N : End ℂ V) (j : ℕ)


variable {U D : Submodule ℂ V} {P : ℤ → Submodule ℂ V} {q : V → V → ℂ}

theorem detects (s : (⨆ p,P p)=U) (a : ∀ x∈U,∀ y∈U,∀ z∈U,q (x+y) z=q x z+q y z)
    (orth : ∀ p r,p≠r → ∀ x∈P p,∀ y∈P r,q x y=0)
    (diag : ∀ p,∀ x∈P p,q x x=0 → x∈D) {x : V} (hx : x∈U) (h : ∀ y∈U,q x y=0) : x∈D := by
  have t (i : ℤ) : P i≤U := (le_iSup P i).trans_eq s
  obtain ⟨f,hf,ef⟩ := (Submodule.mem_iSup_iff_exists_finsupp P x).mp (s.ge hx)
  change (∑ i∈f.support,f i)=x at ef
  have g (y : V) (hy : y∈U) (b : Finset ℤ) : q (∑ i∈b,f i) y=∑ i∈b,q (f i) y := by
    induction b using Finset.induction with
    | empty =>
      have e := a 0 U.zero_mem 0 U.zero_mem y hy
      simpa using e
    | insert i b hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,a _ (t _ (hf _)) _ (U.sum_mem (fun j _ => t j (hf j))) _ hy,ih]
  rw [← ef]
  apply D.sum_mem
  intro i hi
  apply diag _ _ (hf i)
  have r := h _ (t _ (hf i))
  rw [← ef,g _ (t _ (hf i)),Finset.sum_eq_single i (fun m _ hm => orth m i hm _ (hf m) _ (hf i))
    (fun z => (z hi).elim)] at r
  exact r


end SharpPeriods.KashiwaraPrimitive
