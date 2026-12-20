module

public import PeriodFiltrationDegree.Columns
public import PeriodMixedSubobjects.Theorem

@[expose] public section

/-!
# The degree of an induced filtration on a complex subspace
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}


omit [FiniteDimensional ℂ V] in
theorem range_of (m : Bounded M) : ∃ s:Finset ℤ,∀ k,k∉s → M k=M (k-1) := by
  obtain ⟨u,hu⟩ := m.first
  obtain ⟨v,hv⟩ := m.last
  refine ⟨Finset.Ioc u v,fun k hk => le_antisymm ?_ (m.mono (by omega))⟩
  rw [Finset.mem_Ioc] at hk
  by_cases t : k≤u
  · exact (m.mono t).trans (hu.le.trans bot_le)
  exact le_top.trans (hv.ge.trans (m.mono (by omega)))

theorem mono (t : A≤B) : dim A≤dim B := by exact_mod_cast Submodule.finrank_mono t

theorem equality (t : A≤B) (v : dim B≤dim A) : A=B :=
  Submodule.eq_of_le_of_finrank_le t (by exact_mod_cast v)

def rank (M : Flag ℂ V) (A : Submodule ℂ V) (k : ℤ) := dim (A⊓M k)
def weight (M : Flag ℂ V) (A : Submodule ℂ V) := degree (rank M A)

omit [FiniteDimensional ℂ V] in
theorem bounded (m : Bounded M) (A : Submodule ℂ V) : Ends (rank M A) (dim A) := by
  obtain ⟨u,hu⟩ := m.first
  obtain ⟨v,hv⟩ := m.last
  refine ⟨⟨u,fun k hk => ?_⟩,v,fun k hk => ?_⟩
  · rw [rank,bot_unique ((m.mono hk).trans hu.le),inf_bot_eq];simp [dim]
  rw [rank,top_unique (hv.ge.trans (m.mono hk)),inf_top_eq]

variable {s : Finset ℤ} (z : ∀ k,k∉s → M k=M (k-1))
omit [FiniteDimensional ℂ V] in
include z in
theorem dimension_sum (m : Bounded M) (A : Submodule ℂ V) :
    (∑ k∈s,delta (rank M A) k)=dim A :=
  (collapse s (fun k t => by simp [delta,rank,z k t])).symm.trans (bounded m A).mass

omit [FiniteDimensional ℂ V] in
include z in
theorem weight_sum (A : Submodule ℂ V) :
    (∑ k∈s,k*delta (rank M A) k)=weight M A :=
  (collapse s (fun k t => by simp [delta,rank,z k t])).symm


end SharpPeriods.FiltrationDegree
