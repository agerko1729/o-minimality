module

public import PeriodAlgebraicBundleLine.BaseChange
public import PeriodAlgebraicBundleLine.Rotation

@[expose] public section

/-! # Base change for the cohomology of smooth affine sheets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

def Claims : Prop :=
  (∀ s : Finset ℂ, Nonempty (Cut s)) ∧
  (∀ (K R : Type) [Field K] [CommRing R] [Algebra K R] (P : Spread.Smooth K R),
    P.logarithmic = ∅ → Nonempty (Sheet K R P.Index)) ∧
  ∀ (K R I : Type) [Field K] [CharZero K] [CommRing R] [Algebra K R] [Fintype I]
    (X : Sheet K R (Option I)),
    AlgebraicBundleNode.Regular X.complex.op ∧
    ∃ B : X.Frame, ∀ a : K, B.p.eval a ≠ 0 →
      ∃ b : Module.Basis (Fin B.rank) K (Forms.total (X.fiber a).frame).H,
        ∀ i, b i = (X.restrict a).h (B.v i)

theorem verified : Claims := by
  refine ⟨rays,fun _ _ _ _ _ P o => ⟨Sheet.ofSmooth P o⟩,fun _ _ _ _ _ _ _ _ X => ?_⟩
  obtain ⟨B⟩ := X.framed
  exact ⟨X.projection,B,fun a ha => ⟨_,X.basis_apply a B ha⟩⟩

end SharpPeriods.AlgebraicBundleLine
