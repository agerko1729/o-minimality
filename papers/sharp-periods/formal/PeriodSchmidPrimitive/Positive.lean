module

public import PeriodSchmidPrimitive.Pure

@[expose] public section

/-!
# The primitive polarization identities and their sign
-/

noncomputable section

namespace SharpPeriods.SchmidPrimitive

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open SchmidOrbit (Keeps Lowers Orbit space)
variable {n : ℕ} {P : Pieces r n} {D Q Z : Mat r}



variable (h : Orbit P Q D Z) {k : ℕ} {p q : ℤ} {x y : Vec r}
include h

theorem pairing (t : x∈space D (k:ℤ)) (u : y∈space D (k:ℤ)) (v : Z^(k+1) *ᵥ y=0) :
    pair Q (exp Z *ᵥ x) (exp Z *ᵥ y)=coefficient k • pair Q x (Z^k *ᵥ y) := by
  rw [slide (exponential h.nilpotent h.symmetric),mulVec_mulVec,doubled,truncated h.nilpotent v]
  unfold pair
  rw [mulVec_sum,dotProduct_sum]
  simp only [mulVec_smul,dotProduct_smul]
  apply Finset.sum_eq_single k
  · intro j _ e
    change coefficient j • pair Q x (Z^j *ᵥ y)=0
    rw [orthogonal h.skew t (power h.low j u) (by omega),smul_zero]
  simp

theorem separates (t : x∈locus P D Z k p) (u : y∈locus P D Z k q) (e : p≠q) :
    pair Q x (Z^k *ᵥ y)=0 := by
  have b := annihilate h.self (degree (regular h t)) (degree (regular h u)) e
  rw [pairing h t.1.1 u.1.1 u.1.2,smul_eq_zero] at b
  exact b.resolve_left (positive _).ne'

theorem polarizes (t : x∈locus P D Z k p) (e : x≠0) :
    0<(-1:ℝ)^p • pair Q x (Z^k *ᵥ x) := by
  have a : exp Z *ᵥ x≠0 := by
    intro b
    have d' := undo (-Z)
    rw [neg_neg] at d'
    exact e (by rw [← one_mulVec x,← d',← mulVec_mulVec,b,mulVec_zero])
  have b := h.positive.dotProduct_mulVec_pos a
  rw [← mulVec_mulVec,sign (regular h t),mulVec_smul,dotProduct_smul] at b
  change 0<(-1:ℝ)^p • pair Q (exp Z *ᵥ x) (exp Z *ᵥ x) at b
  rw [pairing h t.1.1 t.1.1 t.1.2,smul_comm] at b
  rw [← IsScalarTower.algebraMap_smul ℝ] at b
  exact (smul_pos_iff_of_pos_left (Rat.cast_pos.mpr (positive k))).mp b


end SharpPeriods.SchmidPrimitive
