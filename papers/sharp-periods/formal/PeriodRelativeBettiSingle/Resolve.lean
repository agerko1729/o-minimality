module

public import PeriodRelativeBettiSingle.Lift

@[expose] public section

/-!
# Comparison for a singleton diagram, natural under all maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Single

open scoped BigOperators

open Set Cycles.Chains CategoryTheory

variable (D : Diagram.System shape) (k : ℕ)

theorem resolves : Pair.Resolves D ∅ (target D) k := by
  constructor
  · intro x hx
    rw [projectValue]
    cases k with
    | zero => trivial
    | succ k =>
      change boundary _ _ _ ∈ _
      rw [← diffValue,show D.diff x = 0 from hx.2]
      exact Submodule.zero_mem _
  · rintro _ ⟨z,_,rfl⟩
    rw [projectValue,diffValue,residue_boundary]
  · intro x hx he
    rw [projectValue] at he
    obtain ⟨u,hu⟩ := (residue_eq_zero_iff _).mp he
    refine ⟨put D (k+1) u,put_grade _ _ _,ext D k (D.diff_grade (put_grade _ _ _)) hx.1 ?_⟩
    rw [diffValue,put_value]
    exact (sub_eq_zero.mp (support_empty k hu)).symm
  intro v
  obtain ⟨u,hu⟩ := representative _ _ v
  exact ⟨put D k u,put_cycle _ _ _ hu.isCycle,by rwa [projectValue,put_value]⟩

variable {X : TopCat.{0}} {A : Set X} (e : first D ≃ₜ X) (ha : A = ∅)

def convert := fun j => (asMap e).comp (target D j)

include ha in
theorem converts : Pair.Resolves D A (convert D e) k :=
  (resolves D k).retarget (Cycles.Transport.ofHomeomorph e (fun _ => by simp [ha]))
    (convert D e) (fun _ _ => rfl)

theorem convert_value (z : D.Total) : Pair.project D (convert D e) k z = mapping (asMap e) k (z k (0 : Fin 1)) := by
  change (∑ j : Fin 1, mapping _ _ _) = _
  rw [Fin.sum_univ_one]
  rfl

theorem represents (z : Chain (first D) k) (h : IsCycle ∅ k z) :
    Represents A k (mapping (asMap e) k z) ((converts D k e ha).classes (D.project k (lift D k z h))) := by
  have he := Pair.Resolves.represents (converts D k e ha) (lift D k z h)
  rw [convert_value,show (lift D k z h).val k (0 : Fin 1) = z from put_value D k z] at he
  exact he

end SharpPeriods.Hyperdescent.Single
