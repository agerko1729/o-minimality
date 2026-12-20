module

public import PeriodMarkedAdmissibility.Frame

@[expose] public section

/-!
# The intrinsic Hodge and weight filtrations are coordinate subspaces
-/

noncomputable section

namespace SharpPeriods.MarkedAdmissibility

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]
open AlgebraicBundle (Op)
open MarkedVariation (frame system G a)
open RelativeBetti.Monodromy (forms)


open LogarithmicRows.Frame (sub)
variable (x : Pt B)

theorem bottom_eq : bottom M x=(basis M).sub (range Sum.inl) x := by
  rw [MarkedScheme.bottom,MarkedWeights.bottom,Submodule.map_span,← range_comp,sub,← range_comp]
  congr 2
  funext i
  exact (left M x i).symm

theorem upper_eq : upper M x=(basis M).sub (range Sum.inr) x := by
  rw [MarkedScheme.upper,MarkedWeights.top,Submodule.map_span,← range_comp,sub,← range_comp]
  congr 2
  funext i
  exact (right M x i).symm

theorem full : (basis M).sub univ x=⊤ := by rw [sub,image_univ,Module.Basis.span_eq]
theorem empty : (basis M).sub ∅ x=⊥ := by rw [sub,image_empty,Submodule.span_empty]

theorem adapted : LogarithmicFlags.Adapted (basis M) (system M) := by
  constructor
  · intro p
    by_cases h : p≤0
    · refine ⟨univ,funext fun x => ?_⟩
      change H M x p=_
      rw [H,ite_eq_left h,full]
    by_cases k : p=1
    · subst p
      exact ⟨range Sum.inr,funext (upper_eq M)⟩
    refine ⟨∅,funext fun x => ?_⟩
    change H M x p=_
    rw [H,ite_eq_right h,ite_eq_right k,empty]
  intro i
  fin_cases i
  · exact ⟨∅,funext fun x => (empty M x).symm⟩
  · exact ⟨range Sum.inl,funext (bottom_eq M)⟩
  exact ⟨univ,funext fun x => (full M x).symm⟩

theorem narrow : LogarithmicFlags.Narrow (G M) := by
  intro p
  by_cases h : p≤0
  · exact .inl (fun x => ite_eq_left h)
  right
  intro x
  rw [G,H,ite_eq_right (show ¬p+1≤0 by omega),ite_eq_right (show p+1≠1 by omega)]


end SharpPeriods.MarkedAdmissibility
