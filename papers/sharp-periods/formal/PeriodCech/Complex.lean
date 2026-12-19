module

public import PeriodCech.Forward

@[expose] public section

/-!
# Refinement as a chain map on total complexes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {m l k n : ℕ}
  {U : Cover X m} {V : Cover X l} {A : Set X}
  {D : Diagram.System (shape m)} {E : Diagram.System (shape l)}

theorem Cover.Atlas.diff_column (P : U.Atlas A D) (x : D.Total) (n : ℕ) (i : Index m) :
    P.column i n (D.diff x n i) =
      (shape m).sign i • boundary X n (P.column i (n+1) (x (n+1) i)) +
        ∑ j, coefficient i j • P.column j n (x n j) := by
  rw [D.diff_apply,Pi.add_apply,map_add,D.vert_apply,map_smul,P.horizontal]
  exact congrArg (fun u => (shape m).sign i • u + _) (boundary_mapping _ _).symm

namespace Change

variable {M : Type} [AddCommGroup M] [Module ℂ M] (f : Fin m → Fin l)

theorem vertical (i : Index l) (v : Index m → M) :
    (shape l).sign i • (∑ j, entry f i j • v j) = ∑ j, entry f i j • (shape m).sign j • v j := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : entry f i j = 0
  · simp [h]
  have he : (shape l).sign i = (shape m).sign j :=
    congrArg (fun a => (-1 : ℂ)^a) (entry_support f h).2
  rw [he,smul_comm]

theorem horizontal (i : Index l) (v : Index m → M) :
    (∑ b, coefficient i b • ∑ j, entry f b j • v j) =
      ∑ a, entry f i a • ∑ j, coefficient a j • v j := by
  simp only [Finset.smul_sum,smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,commute f i]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun z : ℂ => z • v j)
    (Finset.sum_congr rfl (fun a _ => mul_comm _ _)))

end Change

namespace Refinement

variable (F : Refinement U V) (P : U.Atlas A D) (Q : V.Atlas A E)

theorem differential (x : D.Total) : E.diff (F.forward P Q x) = F.forward P Q (D.diff x) := by
  funext n i
  apply Q.column_injective i n
  simp only [Cover.Atlas.diff_column,column_forward,map_sum,map_smul,smul_add,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Change.vertical F.chart i _) (Change.horizontal F.chart i _)

def cycle (x : D.cycles k) : E.cycles k :=
  ⟨F.forward P Q x.val,F.grade P Q x.2.1,(F.differential P Q x.val).trans
    ((congrArg (F.forward P Q) x.2.2).trans (map_zero _))⟩

end Refinement
end SharpPeriods.Cech
