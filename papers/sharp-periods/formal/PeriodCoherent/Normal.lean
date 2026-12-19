module

public import PeriodCoherent.Grading

@[expose] public section

/-!
# Only top intersections with all Laurent exponents negative can contribute
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A] [LinearOrder ι] [Fintype ι] {j : ℕ} (k : ℕ)

def Normal (T : Finset ι) (x : Row ι (Free ι A j)) : Prop :=
  ∀ S a u, (x S a).coeff u ≠ 0 → ∀ i ∈ T, i ∈ S ∧ u i < k

theorem Normal.next {T : Finset ι} {x : Row ι (Free ι A j)}
    (h : Normal k T x) (hx : differential (vars ι A) k x = 0) (i : ι) :
    Normal k (insert i T) (x - differential (vars ι A) k (primitive i k x)) := by
  intro S a u hu t ht
  rw [eliminate i k x hx] at hu
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi] at hu
    obtain ⟨hm,hl⟩ := remainder_support _ _ _ _ hu
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hi,hl⟩
    · exact h S a u hm t ht
  · rw [ite_eq_right hi] at hu
    exact (hu rfl).elim

theorem normalize (d : Fin j → ℤ) (c : ℤ) {x : Row ι (Free ι A j)}
    (hx : x ∈ (twist ι A d).numerators c k) (hz : differential (vars ι A) k x = 0) (T : Finset ι) :
    ∃ y ∈ (twist ι A d).numerators c k, Normal k T (x - differential (vars ι A) k y) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,fun _ _ _ _ _ he => (notMem_empty _ he).elim⟩
  | insert i T _ ih =>
    obtain ⟨y,hy,he⟩ := ih
    let z := x - differential (vars ι A) k y
    have hm : z ∈ (twist ι A d).numerators c k :=
      Submodule.sub_mem _ hx (differential_mem d c k hy)
    have hclosed : differential (vars ι A) k z = 0 := by
      rw [show z = _ from rfl,map_sub,hz,differential,square,sub_self]
    refine ⟨y + primitive i k z,Submodule.add_mem _ hy (primitive_mem d c k hm i),?_⟩
    rw [map_add,← sub_sub]
    exact Normal.next k he hclosed i

end SharpPeriods.Coherent
