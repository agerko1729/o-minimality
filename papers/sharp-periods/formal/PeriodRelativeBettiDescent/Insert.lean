module

public import PeriodRelativeBettiDescent.Chart
public import PeriodRelativeBettiDescent.Pair

@[expose] public section

/-!
# The inclusion of each fiber into a covered family is a relative homology equivalence
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set Topology CategoryTheory Cycles Geometric

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  {A : Set X} {D : Set Y} {u : X → B} {b : B} (e : Y ≃ₜ level u b)
  (he : ∀ x, x ∈ D ↔ (e x).1 ∈ A)

def side : D ≃ₜ ↥(A ∩ level u b) where
  toFun z := ⟨(e z.1).1,(he _).mp z.2,(e z.1).2⟩
  invFun z := ⟨e.symm ⟨z.1,z.2.2⟩,(he _).mpr (by rw [e.apply_symm_apply];exact z.2.1)⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv z := Subtype.ext (congrArg (fun w : level u b => w.val) (e.apply_symm_apply ⟨z.1,z.2.2⟩))
  continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

variable [ContractibleSpace B] (F : Atlas u A) (f : Transport.pair D ⟶ Transport.pair A)

include e he F in
theorem insert_iso (hf : ∀ y : Y, f.hom.right y = (e y).1) (k : ℕ) : IsIso ((integral k).map f) := by
  have hr : f.hom.right.hom = (Chains.incl (level u b)).comp e.toHomotopyEquiv.toFun :=
    ContinuousMap.ext hf
  have hl : f.hom.left.hom = (into A (level u b)).comp (side e he).toHomotopyEquiv.toFun := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    exact (ConcreteCategory.congr_hom f.hom.w z).trans (hf z.val)
  apply pair f
  · rw [hl]
    exact (relative b F).comp (homotopy (side e he).toHomotopyEquiv)
  · rw [hr]
    exact (total b F).comp (homotopy e.toHomotopyEquiv)

end SharpPeriods.RelativeBetti.Descent
