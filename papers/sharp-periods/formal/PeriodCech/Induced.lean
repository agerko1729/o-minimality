module

public import PeriodCech.Complex
public import PeriodCech.Classes

@[expose] public section

/-!
# The canonical isomorphism induced by refinement of the open cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {m l k n : ℕ}
  {U : Cover X m} {V : Cover X l} {A : Set X}
  {D : Diagram.System (shape m)} {E : Diagram.System (shape l)}

theorem sum_single {M : Type} [AddCommGroup M] [Module ℂ M] (u : Index m → M) :
    ∑ a : Fin m, u (single a) = ∑ j, (if level j = 0 then (1 : ℂ) else 0) • u j := by
  simp only [ite_smul,one_smul,zero_smul,← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => single a) (fun a _ => by simp)
    (fun a _ b _ h => single_injective h) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨c,hc⟩ := Change.zero_level (Finset.mem_filter.mp hj).2
  exact ⟨c,Finset.mem_univ _,hc⟩

namespace Refinement

variable (F : Refinement U V) (P : U.Atlas A D) (Q : V.Atlas A E)

theorem project (x : D.Total) : Q.project k (F.forward P Q x) = P.project k x := by
  change (∑ i : Fin l, Q.column (single i) k (F.forward P Q x k (single i))) =
    ∑ j : Fin m, P.column (single j) k (x k (single j))
  simp only [column_forward]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,Change.augment]
  exact (sum_single (fun j => P.column j k (x k j))).symm

theorem compare (x : D.cycles k) : Q.compareCycle k (F.cycle P Q x) = P.compareCycle k x := by
  apply image_injective A k
  exact (Q.represents k _).symm.trans ((congrArg (residue A k) (F.project P Q x.val)).trans (P.represents k x))

/-- Independently of the chosen refinement of the indices, the
chain map induces this canonical isomorphism on homology. -/
def classes (k : ℕ) : D.H k ≃ E.H k := (P.equiv k).trans (Q.equiv k).symm

theorem classes_project (x : D.cycles k) :
    classes P Q k (D.project k x) = E.project k (F.cycle P Q x) := by
  apply (Q.equiv k).injective
  rw [classes,Equiv.trans_apply,Equiv.apply_symm_apply,P.equiv_project,Q.equiv_project,F.compare]

theorem choice (F' : Refinement U V) (x : D.cycles k) :
    E.same k (F.cycle P Q x) (F'.cycle P Q x) :=
  (Q.compare_eq k _ _).mp ((F.compare P Q x).trans (F'.compare P Q x).symm)

end Refinement
end SharpPeriods.Cech
