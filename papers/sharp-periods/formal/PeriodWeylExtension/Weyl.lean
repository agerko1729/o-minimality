module

public import PeriodWeylExtension.Operators

@[expose] public section

/-!
# Extension by a polynomial variable or by a delta module
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylExtension

open SpecializationCenter AlgebraicBundleGrowth

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)

/-- The polynomial representation has x raising and ∂ lowering
degree. The closed embedding at zero has ∂ raising and −x lowering. -/
def firstX (K M : Type) [Field K] [AddCommGroup M] [Module K M]
    (delta : Bool) : Module.End K (Coeff M) :=
  if delta then -down K M else up K M

def firstD (K M : Type) [Field K] [AddCommGroup M] [Module K M]
    (delta : Bool) : Module.End K (Coeff M) :=
  if delta then up K M else down K M

variable (delta : Bool)

theorem first_eq : bracket (firstD K M delta) (firstX K M delta) = 1 := by
  cases delta
  · exact bracket_eq
  · have h {R : Type} [Ring R] (x y : R) : x * -y - -y * x = y*x - x*y := by
      rw [mul_neg,neg_mul,neg_sub_neg]
    exact (h (up K M) (down K M)).trans bracket_eq

theorem x_commutes (a : Module.End K M) : Commute (firstX K M delta) (lift a) := by
  cases delta
  · exact up_commutes a
  · exact (down_commutes a).neg_left

theorem d_commutes (a : Module.End K M) : Commute (firstD K M delta) (lift a) := by
  cases delta
  · exact down_commutes a
  · exact up_commutes a

def extend : Weyl K (n+1) (Coeff M) where
  x := Fin.cons (firstX K M delta) (lift ∘ P.x)
  d := Fin.cons (firstD K M delta) (lift ∘ P.d)
  xx i j := by
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact .refl _
    · exact x_commutes delta _
    · exact (x_commutes delta _).symm
    · exact (P.xx a b).map lift
  dd i j := by
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact .refl _
    · exact d_commutes delta _
    · exact (d_commutes delta _).symm
    · exact (P.dd a b).map lift
  dx i j := by
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · rw [ite_eq_left rfl]
      exact first_eq delta
    · rw [ite_eq_right (Fin.succ_ne_zero b).symm]
      exact Tower.bracket_zero (d_commutes delta _)
    · rw [ite_eq_right (Fin.succ_ne_zero a)]
      exact Tower.bracket_zero (x_commutes delta _).symm
    · change lift (P.d a) * lift (P.x b) - lift (P.x b) * lift (P.d a) = _
      rw [← map_mul,← map_mul,← map_sub]
      change lift (bracket (P.d a) (P.x b)) = _
      rw [P.dx]
      split <;> simp_all

def tail : Symbol n → Symbol (n+1) := Sum.map Fin.succ Fin.succ

@[simp] theorem tail_weight (i : Symbol n) : weight (tail i) = weight i := by cases i <;> rfl

@[simp] theorem action_tail (i : Symbol n) : (extend P delta).action (tail i) = lift (P.action i) := by
  cases i <;> rfl

def normal : Symbol (n+1) := if delta then .inl 0 else .inr 0
def extra : Symbol (n+1) := if delta then .inr 0 else .inl 0

theorem cases_symbol (i : Symbol (n+1)) :
    i = normal delta ∨ i = extra delta ∨ ∃ j, i = tail j := by
  cases i with
  | inl a =>
    refine Fin.cases ?_ (fun j => .inr (.inr ⟨.inl j,rfl⟩)) a
    cases delta <;> simp [extra, normal]
  | inr a =>
    refine Fin.cases ?_ (fun j => .inr (.inr ⟨.inr j,rfl⟩)) a
    cases delta <;> simp [extra, normal]

end SharpPeriods.WeylExtension
