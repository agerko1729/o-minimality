module

public import PeriodCech.Cover
public import Mathlib.Algebra.Module.BigOperators
public import PeriodDiagram.Composition

@[expose] public section

/-!
# Cancellation of two-step composites in the relative Čech diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Diagram

def pointDiagram (m : ℕ) : System (shape m) where
  X _ := TopCat.of Unit
  map _ _ _ := ContinuousMap.id _

theorem point_cancel (m : ℕ) : (pointDiagram m).Cancel := by
  intro i j
  change Index m at i j
  let u := atom (ContinuousMap.id Unit)
  change ∑ t : Index m, ∑ e, ∑ f, ((shape m).weight i t e * (shape m).weight t j f) • u = 0
  have he (t : Index m) : (∑ e, ∑ f, (shape m).weight i t e * (shape m).weight t j f) =
      coefficient i t * coefficient t j := by
    rw [← Finset.sum_mul_sum]
    exact congrArg₂ (· * ·) (weight_sum i t) (weight_sum t j)
  simp only [← Finset.sum_smul]
  have hh := (Finset.sum_congr rfl (fun t (_ : t ∈ Finset.univ) => he t)).trans (coefficient_sq i j)
  exact (congrArg (fun v : ℂ => v • u) hh).trans (zero_smul _ _)

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m : ℕ} {U : Cover X m} {A : Set X}
  {D : System (shape m)} (T : U.Atlas A D)

theorem run (i j : Index m) (e : (shape m).Two i j) : (T.map i).comp (D.run e) = T.map j := by
  obtain ⟨t,a,b⟩ := e
  change (T.map i).comp ((D.map i t a).comp (D.map t j b)) = _
  rw [← ContinuousMap.comp_assoc,T.comm,T.comm]

include T in
theorem cancel : D.Cancel := by
  refine (point_cancel m).transfer (fun i j e f _ => ?_)
  apply ContinuousMap.ext
  intro x
  apply (T.embedding _).injective
  exact DFunLike.congr_fun ((T.run _ _ e).trans (T.run _ _ f).symm) x

end Cover.Atlas
end SharpPeriods.Cech
