module

public import PeriodHodge.Operations
public import PeriodHodge.Metric
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Differentiation of a horizontal Hodge grading

The lowering and raising fields in the flat frame are opposite
Wirtinger derivatives of the grading. Commutation of second derivatives
and the two grading identities force their mixed derivative.
-/

noncomputable section

open Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

/-- An intermediate differential description of a polarized grading.
The fields in this structure will be calculated from the Hodge
filtration and its flat polarization. -/
structure Grading (U : Set ℂ) (r : ℕ) where
  isOpen : IsOpen U
  G : ℂ → Mat r
  H : ℂ → Mat r
  smoothG : ∀ z ∈ U, Smooth G z
  smoothH : ∀ z ∈ U, Smooth H z
  pos : ∀ z ∈ U, (H z).PosDef
  herm : ∀ z ∈ U, Adjoint (H z) (G z) (G z)
  lower : ∀ z ∈ U, bracket (G z) (dz G z) = -dz G z
  upper : ∀ z ∈ U, bracket (G z) (-db G z) = -db G z
  adj : ∀ z ∈ U, Adjoint (H z) (dz G z) (-db G z)
  metric : ∀ z ∈ U, dz H z = -(H z * dz G z + H z * dz G z)

namespace Grading

variable {U : Set ℂ} {r : ℕ} (F : Grading U r) {z : ℂ} (hz : z ∈ U)

abbrev T := dz F.G

abbrev S (w : ℂ) := -db F.G w

def C (w : ℂ) := bracket (F.T w) (F.S w)

include hz

theorem smoothT : Smooth F.T z := (F.smoothG z hz).w _

theorem smoothS : Smooth F.S z := ((F.smoothG z hz).w _).neg

theorem adjC : Adjoint (F.H z) (F.C z) (F.C z) := by
  have h := F.adj z hz
  have k := h.flip (F.pos z hz).isHermitian
  exact (h.mul k).sub (k.mul h)

theorem dz_S_eq : dz F.S z = -db F.T z := by
  change W (-I) (fun x => -W I F.G x) z = -W I (W (-I) F.G) z
  rw [w_neg, w_comm (-I) I (F.smoothG z hz)]

theorem db_T : db F.T z = -F.C z := by
  let A := db F.T z
  have h₁ : bracket (F.G z) A + F.C z = -A := by
    have e : (fun x => bracket (F.G x) (F.T x)) =ᶠ[𝓝 z] fun x => -F.T x :=
      Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun x hx => F.lower x hx)
    have h := w_congr I e
    rw [w_bracket _ (F.smoothG z hz) (F.smoothT hz), w_neg] at h
    have k : bracket (W I F.G z) (F.T z) = F.C z := by
      simp only [C, bracket, S, db, mul_neg, neg_mul]
      abel
    rwa [k] at h
  have h₂ : -bracket (F.G z) A + F.C z = -A := by
    have e : (fun x => bracket (F.G x) (F.S x)) =ᶠ[𝓝 z] F.S :=
      Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun x hx => F.upper x hx)
    have h := w_congr (-I) e
    rw [w_bracket _ (F.smoothG z hz) (F.smoothS hz)] at h
    change bracket (F.G z) (dz F.S z) + F.C z = dz F.S z at h
    rw [F.dz_S_eq hz] at h
    have k : bracket (F.G z) (-A) = -bracket (F.G z) A := by
      simp only [bracket, mul_neg, neg_mul]
      abel
    rwa [k] at h
  have he : bracket (F.G z) A = 0 := by
    ext i j
    exact neg_eq_self.mp (congrArg (fun X : Mat r => X i j) (add_right_cancel (h₂.trans h₁.symm)))
  rw [he, zero_add] at h₁
  rw [h₁, neg_neg]

theorem dz_S : dz F.S z = F.C z := by rw [F.dz_S_eq hz, F.db_T hz, neg_neg]

end Grading

end SharpPeriods.Hodge
