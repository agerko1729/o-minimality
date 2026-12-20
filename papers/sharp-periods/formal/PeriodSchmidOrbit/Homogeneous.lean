module

public import PeriodSchmidOrbit.Horizontal

@[expose] public section

/-!
# Restriction of the commuting operator to a homogeneous piece
-/

noncomputable section

namespace SharpPeriods.SchmidOrbit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
variable {n : ℕ} (P : Pieces r n) {D Z : Mat r}



abbrev space (D : Mat r) (k : ℤ) := Module.End.eigenspace D.mulVecLin (k:ℂ)
abbrev lift (D Z : Mat r) (k : ℤ) := (exp Z).mulVecLin.comp (space D k).subtype

theorem mem_space (k : ℤ) (v : Vec r) : v∈space D k ↔ D *ᵥ v=(k:ℂ) • v :=
  Module.End.mem_eigenspace_iff

theorem action (h : Lowers D Z) (q : IsNilpotent Z) {k : ℤ} (v : space D k) :
    grade D Z *ᵥ lift D Z k v=(k:ℝ) • lift D Z k v := by
  change grade D Z *ᵥ (exp Z *ᵥ v.val)=(k:ℝ) • (exp Z *ᵥ v.val)
  rw [mulVec_mulVec,conjugate h q,← mulVec_mulVec,(mem_space k _).mp v.property,
    mulVec_smul,Grade.real]

variable {P} {Q : Mat r}
namespace Orbit
variable (h : Orbit P Q D Z)
include h

theorem commutes : Commute (SchmidSplit.invariant P (grade D Z)) D ∧
    Commute (SchmidSplit.invariant P (grade D Z)) Z := by
  obtain ⟨a,b⟩ := h.system.commutes
  have u := (a.add_right b).smul_right (1/2:ℝ)
  have v := (a.sub_right b).smul_right (1/4:ℝ)
  have f : (1/2:ℝ) • (grade D Z+grade D (-Z))=D := by unfold grade;module
  have g : (1/4:ℝ) • (grade D Z-grade D (-Z))=Z := by unfold grade;module
  rw [f] at u
  rw [g] at v
  exact ⟨u,v⟩

def piece (k : ℤ) : Grade P Q (grade D Z) (grade D (-Z)) (space D k) k where
  system := h.system
  f := lift D Z k
  g := lift D (-Z) k
  injectF := (mulVec_injective_of_isUnit (isUnit_exp Z)).comp Subtype.val_injective
  injectG := (mulVec_injective_of_isUnit (isUnit_exp (-Z))).comp Subtype.val_injective
  J := (SchmidSplit.invariant P (grade D Z)).mulVecLin.restrict (by
    intro v hv
    apply (mem_space k _).mpr
    change D *ᵥ (_ *ᵥ v)=(k:ℂ) • (_ *ᵥ v)
    rw [mulVec_mulVec,← h.commutes.1.eq,← mulVec_mulVec,(mem_space k _).mp hv,mulVec_smul])
  fJ v := by
    change exp Z *ᵥ (_ *ᵥ v.val)=_ *ᵥ (exp Z *ᵥ v.val)
    rw [mulVec_mulVec,mulVec_mulVec,h.commutes.2.exp_right.eq]
  gJ v := by
    change exp (-Z) *ᵥ (_ *ᵥ v.val)=_ *ᵥ (exp (-Z) *ᵥ v.val)
    rw [mulVec_mulVec,mulVec_mulVec,h.commutes.2.neg_right.exp_right.eq]
  first := action h.low h.nilpotent
  second := action h.low.neg h.nilpotent.neg
end Orbit


end SharpPeriods.SchmidOrbit
