module

public import PeriodRelativeBettiSingle.Fiber
public import PeriodGeometricEvaluation.Tame

@[expose] public section

/-!
# Ordinary cycles as singleton diagram classes
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricSingle

open AlgebraicBundleDiagram AlgebraicBundleSheet Hyperdescent.Single
open Diagram.System Cycles.Chains
open scoped AffineRings Schemes

variable {D T : Diagram.System shape} (f : D.Morphism T) (k : ℕ)

variable (D) (z : Chain (first D) k) (h : IsCycle ∅ k z)

abbrev class_ := D.classOf k (lift D k z h)

theorem project_eq : D.identify k (D.project k (lift D k z h)) = class_ D k z h := rfl

theorem represent : Represents ∅ k z ((resolves D k).linear (class_ D k z h)) := by
  rw [← project_eq,(resolves D k).linear_apply]
  have e := (resolves D k).represents (lift D k z h)
  rw [projectValue,show (lift D k z h).val k 0 = z from put_value D k z] at e
  exact e

variable {D}
abbrev push := mapping (f.map 0) k z

include h in
theorem pushed : IsCycle ∅ k (push f k z) := by
  rw [← GeometricEvaluation.cycle_iff] at h ⊢
  cases k with
  | zero => exact .inl rfl
  | succ k =>
    have e : boundary _ k z = 0 := h.resolve_left (Nat.succ_ne_zero k)
    right
    change boundary _ k (mapping _ _ _) = 0
    rw [boundary_mapping,e,map_zero]

theorem natural : f.betti k (class_ D k z h) = class_ T k (push f k z) (pushed f k z h) := by
  change T.classOf k ⟨f.lift _,f.cycle (lift D k z h).prop⟩ = _
  apply congrArg (T.classOf k)
  apply Subtype.ext
  refine Hyperdescent.Single.ext T k (f.cycle (lift D k z h).prop).1 (put_grade _ _ _) ?_
  change mapping (f.map 0) k (put D k z k 0) = put T k (push f k z) k 0
  rw [put_value,put_value]

end SharpPeriods.GeometricSingle
