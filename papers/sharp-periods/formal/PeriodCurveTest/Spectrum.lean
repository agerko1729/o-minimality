module

public import PeriodCurveTest.Arc
public import PeriodGeometry.RealResidue
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-!
# Equivalence of quasi-unipotence and rational exponents for logarithmic disc equations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Matrix.Norms.Operator
open Matrix Module Exponential

variable {r : ℕ}

/-- Restrict the residue to an eigenspace of its exponential. -/
theorem logarithm_eigenvalue {B : Mat r} {a u : ℂ}
    (h : (endo (NormedSpace.exp (u • B))).HasEigenvalue a) :
    ∃ b, (endo B).HasEigenvalue b ∧ Complex.exp (u*b) = a := by
  let E := NormedSpace.exp (u • B)
  let P := (endo E).eigenspace a
  have he : Commute B E := ((Commute.refl B).smul_right u).exp_right
  have hs : ∀ v ∈ P, endo B v ∈ P := by
    intro v hv
    apply End.mem_eigenspace_iff.mpr
    have hw : E *ᵥ v = a • v := End.mem_eigenspace_iff.mp hv
    change E *ᵥ (B *ᵥ v) = a • (B *ᵥ v)
    rw [mulVec_mulVec,← he.eq,← mulVec_mulVec,hw,mulVec_smul]
  let : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr h
  obtain ⟨b,hb⟩ := End.exists_eigenvalue ((endo B).restrict hs)
  obtain ⟨v,hv,h0⟩ := hb.exists_hasEigenvector
  have hn : v.val ≠ 0 := fun h => h0 (Subtype.ext h)
  have hx : B *ᵥ v.val = b • v.val := congrArg Subtype.val (End.mem_eigenspace_iff.mp hv)
  have hy : E *ᵥ v.val = a • v.val := End.mem_eigenspace_iff.mp v.property
  refine ⟨b,End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hx,hn⟩,?_⟩
  have hk : (B - b • 1)^1 *ᵥ v.val = 0 := by rw [pow_one,sub_mulVec,smul_mulVec,one_mulVec,hx,sub_self]
  have hw : u • B = (u*b) • 1 + u • (B - b • 1) := by
    rw [smul_sub,smul_smul,← add_sub_assoc,add_sub_cancel_left]
  unfold E at hy
  rw [hw,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),scalar_exp,
    ← mulVec_mulVec,smul_mulVec,one_mulVec,exp_killed hk] at hy
  exact smul_left_injective ℂ hn (by simpa using hy)

theorem spectrum_iff {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (ha : ContinuousAt A 0) :
    QuasiUnipotent F.M ↔ RationalSpectrum (A 0) := by
  refine ⟨fun h _ hb => F.rational ha h hb,fun h => quasi_of_roots fun a he => ?_⟩
  rw [Disc.eigenvalue_iff_root,F.charpoly ha,← Disc.eigenvalue_iff_root] at he
  obtain ⟨b,hb,rfl⟩ := logarithm_eigenvalue he
  obtain ⟨q,rfl⟩ := h b hb
  exact rational_phase q

end SharpPeriods.CurveTest
