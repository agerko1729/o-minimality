module

public import PeriodCech.ComplexMap

@[expose] public section

/-!
# Sign tests for constructible complex loci
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes MvPolynomial Volumes
open Sphere (read CSpace)

/-- Arbitrary Boolean combinations of polynomial zero tests,
including locally closed affine charts. -/
def Constructible {n : ℕ} (X : Set (CSpace n)) (d : ℕ) :=
  ∃ A : Finset (CPoly n), A.card ≤ d ∧ (∀ p ∈ A, p.totalDegree ≤ d) ∧
    ∀ x y, (∀ p ∈ A, eval x p = 0 ↔ eval y p = 0) → (x ∈ X ↔ y ∈ X)

namespace Constructible

variable {n d : ℕ} {X : Set (CSpace n)}

theorem mono (h : Constructible X d) {e : ℕ} (he : d ≤ e) : Constructible X e := by
  obtain ⟨A,hc,hd,ha⟩ := h
  exact ⟨A,hc.trans he,fun _ hp => (hd _ hp).trans he,ha⟩

theorem zeros (A : Finset (CPoly n)) (hc : A.card ≤ d) (hd : ∀ p ∈ A, p.totalDegree ≤ d) :
    Constructible {x | ∀ p ∈ A, eval x p = 0} d :=
  ⟨A,hc,hd,fun _ _ h => forall_congr' fun p => imp_congr_right (h p)⟩

theorem real (h : Constructible X d) : Signs (realSet X) (d+d) := by
  obtain ⟨A,hc,hd,ha⟩ := h
  refine ⟨A.image ComplexPolynomial.sq,fun x y ht => ha _ _ (fun p hp => ?_),
    Finset.card_image_le.trans (hc.trans (Nat.le_add_right ..)),?_⟩
  · have hh := ht _ (Finset.mem_image_of_mem ComplexPolynomial.sq hp)
    change 0 < eval x (ComplexPolynomial.sq p) ↔ 0 < eval y (ComplexPolynomial.sq p) at hh
    rw [ComplexPolynomial.sq_eval,ComplexPolynomial.sq_eval,Complex.normSq_pos,Complex.normSq_pos] at hh
    exact not_iff_not.mp hh
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  exact ComplexPolynomial.sq_degree p (hd _ hp)

end Constructible
end SharpPeriods.Cech
