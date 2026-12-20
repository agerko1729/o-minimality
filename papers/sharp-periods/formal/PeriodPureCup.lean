module

public import PeriodPureCup.Integral

@[expose] public section

/-! # Cup products on integral period classes in degree one -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureCup
open Cycles.Chains Cycles.Transport RelativeBetti
variable {X : TopCat.{0}} {n : ℕ}

structure Claims : Prop where
  integral_representative : ∀ (X : TopCat.{0}) (n : ℕ) (x : V X n),
    x ∈ lattice (P X) n ↔ ∃ f, Reads f x ∧ Integral f
  representatives : ∀ (X : TopCat.{0}) (x y : V X 1) (f g : Raw X 1),
    Reads f x → Reads g y → Reads (prod f g) (cup X x y)
  exactness : ∀ (X : TopCat.{0}) (x y : V X 1) (f g : Raw X 1),
    Reads f x → Reads g y → (cup X x y = 0 ↔ ∃ u : Raw X 1, diff u = prod f g)
  skew : ∀ (X : TopCat.{0}) (x y : V X 1), cup X x y = -cup X y x
  integral : ∀ (X : TopCat.{0}) (x y : V X 1),
    x ∈ lattice (P X) 1 → y ∈ lattice (P X) 1 → cup X x y ∈ lattice (P X) 2
  conjugate : ∀ (X : TopCat.{0}) (n : ℕ) [Module.Finite ℤ (HZ (P X) n)],
    conjugation X n = RationalHodge.conjugate (full (P X) n)
  real : ∀ (X : TopCat.{0}) (x y : V X 1),
    conjugation X 2 (cup X x y) = cup X (conjugation X 1 x) (conjugation X 1 y)

theorem verified : Claims where
  integral_representative _ _ := lattice_iff
  representatives _ _ _ _ _ := reads
  exactness _ _ _ _ _ := criterion
  skew _ := anti
  integral _ _ _ := integral
  conjugate _ _ _ := real
  real _ := reality

end SharpPeriods.PureCup
