module

public import PeriodProj.Ambient

@[expose] public section

/-!
# The degree-zero subalgebra on a standard open
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} (A : Type*) [CommRing A] {R : Type*} [CommRing R] [Algebra A R]
  (p : ι → R) (S : Face ι)

def chart : Subalgebra A (Loc p S) := Algebra.adjoin A (generators p S)

def frac (i j : ι) (h : j ∈ S.val) : chart A p S :=
  ⟨ratio p S i j h,Algebra.subset_adjoin ⟨i,j,h,rfl⟩⟩

theorem frac_self (i : ι) (h : i ∈ S.val) : frac A p S i i h = 1 :=
  Subtype.ext (self p S i h)

theorem frac_mul (i j l : ι) (hj : j ∈ S.val) (hl : l ∈ S.val) :
    frac A p S i j hj * frac A p S j l hl = frac A p S i l hl :=
  Subtype.ext (cross p S i j l hj hl)

theorem frac_unit (i j : ι) (hi : i ∈ S.val) (hj : j ∈ S.val) : IsUnit (frac A p S i j hj) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨frac A p S j i hi,by rw [frac_mul,frac_self]⟩

theorem induction {P : chart A p S → Prop}
    (var : ∀ i j h, P (frac A p S i j h)) (const : ∀ a, P (algebraMap A (chart A p S) a))
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ x y, P x → P y → P (x*y))
    (x : chart A p S) : P x := by
  obtain ⟨x,hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain ⟨i,j,h,rfl⟩ := h; exact var _ _ _
  | algebraMap a => exact const a
  | add x y hx hy ih₁ ih₂ => exact add _ _ ih₁ ih₂
  | mul x y hx hy ih₁ ih₂ => exact mul _ _ ih₁ ih₂

end SharpPeriods.Proj
