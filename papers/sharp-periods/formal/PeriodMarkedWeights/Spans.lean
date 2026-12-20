module

public import PeriodMarkedMotion

@[expose] public section

/-!
# The weight-zero subspace and logarithmic Hodge step
-/

noncomputable section

namespace SharpPeriods.MarkedWeights

open Set Function CategoryTheory Filter MarkedLine MarkedMotion
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m) (x : S)


abbrev bottom := Submodule.span ℂ (range (eta (F.distinct x)))
abbrev top := Submodule.span ℂ (range (omega (F.distinct x)))
def W : Fin 3 → Submodule ℂ (F.V x) := ![⊥,bottom F x,⊤]
def H : Fin 3 → Submodule ℂ (F.V x) := ![⊤,top F x,⊥]
def centers : Fin 2 → ℤ := ![0,2]

theorem shift_mem (a : Fin m → ℂ) : shift F x a ∈ bottom F x :=
  (bottom F x).sum_mem (fun _ _ => (bottom F x).smul_mem _ (Submodule.subset_span (mem_range_self _)))

theorem integral (j : Fin m) :
    eta (F.distinct x) j ∈ RelativeBetti.lattice (F.space.pair x) 1 :=
  (cuts (F.distinct x)).dual_integral (.inl j)

theorem covers : bottom F x ⊔ top F x=⊤ := by
  refine top_unique ((spanning (F.distinct x)).trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨j|i,rfl⟩
  · exact (le_sup_left : bottom F x ≤ _) (Submodule.subset_span (mem_range_self j))
  exact (le_sup_right : top F x ≤ _) (Submodule.subset_span (mem_range_self i))

theorem parallel {y : S} (γ : Path x y) :
    (bottom F x).map (F.move γ).toLinearMap=bottom F y := by
  rw [bottom,Submodule.map_span,← Set.range_comp]
  exact congrArg (fun f => Submodule.span ℂ (range f))
    (funext (fun j => F.constant γ 1 γ.target j))

theorem graded (A : ArrayLog n m) (i : Fin n) :
    (bottom F x).mkQ (F.frame x A (.inr i))=(bottom F x).mkQ (omega (F.distinct x) i) := by
  rw [Family.frame_right,map_sub,show (bottom F x).mkQ (shift F x (A i))=0 from
    (Submodule.Quotient.mk_eq_zero _).mpr (shift_mem F x _),sub_zero]


end SharpPeriods.MarkedWeights
