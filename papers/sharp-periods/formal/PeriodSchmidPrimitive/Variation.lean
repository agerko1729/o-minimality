module

public import PeriodSchmidPrimitive.Form
public import PeriodSchmidPure.Theorem

@[expose] public section

/-!
# The primitive polarization theorem for a horizontal polarized period map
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

open SchmidScale (weight initial head part graded lift dualForm drops Flag)
variable {d : Fin r → ℤ} {X Y : Flag r} {k : ℕ} {p : ℤ} {x y : Vec r}


theorem same (a : ℂ) (u : a≠0) : Representatives d (a • Z) X Y k p = Representatives d Z X Y k p := by
  ext v
  change (_ ∧ (a • Z)^(k+1) *ᵥ v∈weight d (-(k:ℤ)-3)) ∧ _ ↔
    (_ ∧ Z^(k+1) *ᵥ v∈weight d (-(k:ℤ)-3)) ∧ _
  rw [smul_pow,smul_mulVec,(weight _ _).smul_mem_iff (pow_ne_zero _ u)]

def primitiveForm (Q N : Mat r) (k : ℕ) (x y : Vec r) :=
  pair Q x ((Complex.I • N)^k *ᵥ y)

structure Polarized (d : Fin r → ℤ) (Q N : Mat r) (X Y : Flag r) : Prop where
  opposed : ∀ j p,SchmidScale.Pair (X p) (Y (p-j)) (weight d (j-1)) (weight d j)
  descends : ∀ (k : ℕ) x y,x∈weight d k → y∈weight d k →
    x∈weight d ((k:ℤ)-1) ∨ y∈weight d ((k:ℤ)-1) → primitiveForm Q N k x y=0
  positive : ∀ k p x,x∈Representatives d N X Y k p → x∉weight d ((k:ℤ)-1) →
    0<(-1:ℝ)^p • primitiveForm Q N k x x
  orthogonal : ∀ k p q x y,x∈Representatives d N X Y k p → y∈Representatives d N X Y k q →
    p≠q → primitiveForm Q N k x y=0

theorem polarized {F : Hodge.Flag Hodge.upper r n} {N : Mat r}
    (h : SchmidPure.Deck F N) (j : SchmidCoordinates.Lefschetz N d) (w : IsNilpotent N)
    (v : SchmidPure.LimitFlags F N X Y) : Polarized d F.Q N X Y := by
  obtain ⟨b,U,u⟩ := SchmidPure.rescaled_metric h j w v
  have g := (j.smul _ Complex.I_ne_zero).drops
  have f (i p) : Representatives d (Complex.I • N) X Y i p=Representatives d N X Y i p :=
    same _ Complex.I_ne_zero
  refine ⟨u.opposed,fun _ _ _ a t m => descends b g a t m,fun i p' x' t r' => ?_,fun i p' q x' y' t l e => ?_⟩
  · rw [← f] at t
    exact definite b g u t r'
  rw [← f] at t l
  exact distinct b g u t l e


end SharpPeriods.SchmidPrimitive
