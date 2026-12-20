module

public import PeriodSaitoExact.Theorem
public import PeriodKashiwaraWeights.Theorem

@[expose] public section

/-!
# Hodge symmetry on each original grade determines the total degree
-/

noncomputable section

namespace SharpPeriods.SaitoDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}
open FiltrationDegree (weight rank delta reverse degree Ends mono)
open KashiwaraWeights (Chain steps)
open KashiwaraNumbers (Balanced)
variable {l : ℕ} {U : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ}


omit [FiniteDimensional ℂ V] in
theorem symmetry (g : Chain U c) (b : ∀ i,Balanced M (U i.castSucc) (U i.succ) (c i)) (i : ℤ) :
    Balanced M (steps U c (i-1)) (steps U c i) i := by
  by_cases h : ∃ j,c j=i
  · obtain ⟨j,rfl⟩ := h
    rw [g.exact_step,g.previous]
    exact b j
  rw [KashiwaraWeights.empty U c i (by simpa using h)]
  intro p
  simp [jump]

def profile (W M : Flag ℂ V) (k p : ℤ) := delta (rank W (M (-p))) k

omit [FiniteDimensional ℂ V] in
theorem profile_ends (m : Bounded (reverse M)) (k : ℤ) :
    Ends (profile W M k) (delta (rank W ⊤) k) := by
  have q (j : ℤ) := FiltrationDegree.bounded m (W j)
  convert (q k).sub (q (k-1)) using 1
  · ext p;simp only [profile,delta,rank,reverse,inf_comm]
  simp only [delta,rank,top_inf_eq]

omit [FiniteDimensional ℂ V] in
theorem exact_degree (m : Bounded (reverse M)) (k : ℤ) (g : Balanced M (W (k-1)) (W k) k) :
    2*degree (profile W M k)= -(k*delta (rank W ⊤) k) := by
  rw [two_mul,←neg_mul]
  apply FiltrationDegree.exact_degree (profile_ends m k)
  intro p
  rw [profile,profile,show -(-k-1-p)=k+1-(-p) by omega]
  simpa only [delta,rank,jump,top_inf_eq] using g (-p)

omit [FiniteDimensional ℂ V] in
theorem balanced (w : Bounded W) (m : Bounded (reverse M))
    (g : ∀ k,Balanced M (W (k-1)) (W k) k) :
    weight W ⊤+2*weight (reverse M) ⊤=0 := by
  obtain ⟨J,j⟩ := FiltrationDegree.range_of w
  have x : rank (reverse M) ⊤=fun i => ∑ k∈J,profile W M k i := by
    ext i;rw [rank,top_inf_eq];exact (FiltrationDegree.dimension_sum j w _).symm
  rw [←FiltrationDegree.weight_sum j,weight,x,(FiltrationDegree.sum J _ _ (profile_ends m)).2,Finset.mul_sum]
  simp_rw [exact_degree m _ (g _)]
  rw [Finset.sum_neg_distrib,add_neg_cancel]


end SharpPeriods.SaitoDegree
