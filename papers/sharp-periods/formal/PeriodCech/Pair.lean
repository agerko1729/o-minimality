module

public import PeriodCech.Complex
public import PeriodDiagram.Descend

@[expose] public section

/-!
# Evaluating a cochain on pushed chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {m l k n : ℕ}
  {U : Cover X m} {V : Cover X l} {A : Set X}
  {D : Diagram.System (shape m)} {E : Diagram.System (shape l)}
namespace Refinement

variable (F : Refinement U V) (P : U.Atlas A D) (Q : V.Atlas A E)

def pullback (L : E.Cochain) : D.Cochain :=
  fun a j => F.weight j • (L a (F.target j)).comp (mapping (F.link P Q j) a)

theorem pullback_apply (L : E.Cochain) (j : Index m) (x : Chain (D.X j) n) :
    (∑ i, L n i (F.term P Q n i j x)) = F.pullback P Q L n j x := by
  rw [Finset.sum_eq_single (F.target j)]
  · rw [term_same,LinearMap.smul_apply,map_smul]
    rfl
  · intro i _ hi
    rw [term_ne _ _ _ _ hi.symm,LinearMap.zero_apply,map_zero]
  simp

theorem read_period (L : E.Cochain) (x : D.Total) (k : ℕ) :
    L.total k (F.forward P Q x) = (F.pullback P Q L).total k x := by
  change (∑ a ∈ Finset.range (k+1), ∑ i, L a i (∑ j, F.term P Q a i j (x a j))) =
    ∑ a ∈ Finset.range (k+1), ∑ j, F.pullback P Q L a j (x a j)
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => F.pullback_apply P Q L j _)

theorem supports {S : ∀ n j, Set (Simp (D.X j) n)} {T : ∀ n i, Set (Simp (E.X i) n)}
    (h : ∀ n j, ∀ σ ∈ S n j, (F.link P Q j).comp σ ∈ T n (F.target j))
    {x : D.Total} (hx : ∀ n j, x n j ∈ Chains.supports (S n j)) :
    ∀ n i, F.forward P Q x n i ∈ Chains.supports (T n i) := by
  intro a i
  change (∑ j, F.term P Q a i j (x a j)) ∈ Chains.supports (T a i)
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases he : F.target j = i
  · subst i
    rw [term_same,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (supports_push (h a j) (hx a j))
  rw [term_ne _ _ _ _ he,LinearMap.zero_apply]
  exact Submodule.zero_mem _

end Refinement
end SharpPeriods.Cech
