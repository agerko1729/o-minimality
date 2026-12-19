module

public import PeriodCoherent.Degree

@[expose] public section

/-!
# The graded pieces of a polynomial module and free twists
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable (ι A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] [Module (Poly ι A) M]

/-- The only graded-module operations used in the localization argument.
The pieces need not exhaust the ambient module. -/
structure Pieces where
  piece : ℤ → Submodule A M
  mul : ∀ {b c : ℤ} {r : Poly ι A} {x : M}, r ∈ forms ι A b → x ∈ piece c →
    r • x ∈ piece (b+c)

abbrev Free (j : ℕ) := Fin j → Poly ι A

variable {M} {j : ℕ}

def twist (d : Fin j → ℤ) : Pieces ι A (Free ι A j) where
  piece c := Submodule.pi Set.univ (fun i => forms ι A (c-d i))
  mul := by
    intro b c r x hr hx i _
    change r * x i ∈ forms ι A (b+c-d i)
    rw [add_sub_assoc]
    exact forms_mul hr (hx i (Set.mem_univ i))

variable {ι A}

theorem mem_twist (d : Fin j → ℤ) (c : ℤ) (x : Free ι A j) :
    x ∈ (twist ι A d).piece c ↔ ∀ i, x i ∈ forms ι A (c-d i) := by simp [twist]

namespace Pieces

variable (W : Pieces ι A M) [IsScalarTower A (Poly ι A) M]

/-- A homogeneous presentation by finitely many generators. -/
def Generated : Prop :=
  ∃ j : ℕ, ∃ d : Fin j → ℤ, ∃ f : Free ι A j →ₗ[Poly ι A] M,
    ∀ c, ((twist ι A d).piece c).map (f.restrictScalars A) = W.piece c

def relations (d : Fin j → ℤ) (f : Free ι A j →ₗ[Poly ι A] M) : Pieces ι A (Free ι A j) where
  piece c := (twist ι A d).piece c ⊓ (f.restrictScalars A).ker
  mul := by
    intro b c r x hr hx
    refine ⟨(twist ι A d).mul hr hx.1,?_⟩
    change f (r • x) = 0
    rw [map_smul,show f x = 0 from hx.2,smul_zero]

end Pieces

end SharpPeriods.Coherent
