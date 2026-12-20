module

public import PeriodSchmidPrimitive.Initial

@[expose] public section

/-!
# The primitive pairing on the associated grade includes all lower-weight ambiguity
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


def Vanishes (d : Fin r → ℤ) (Q : Mat r) := ∀ i j,d i+d j<0 → Q i j=0

variable (t : Vanishes d Q)
include t
theorem leading_form {a : ℤ} (m : x∈weight d a) (b : y∈weight d (-a)) :
    pair Q x y=pair (dualForm d Q) (head d a *ᵥ x) (head d (-a) *ᵥ y) := by
  unfold pair dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change star (x i)*(Q *ᵥ y) i=star ((head d a *ᵥ x) i) * (dualForm d Q *ᵥ (head d (-a) *ᵥ y)) i
  rw [SchmidScale.head_apply]
  by_cases w : a<d i
  · simp [m i w]
  change star (x i)*(∑ j,Q i j*y j)=_*(∑ j,dualForm d Q i j*(head d (-a) *ᵥ y) j)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [SchmidScale.head_apply]
  by_cases e : -a<d j
  · simp [b j e]
  by_cases z : d i+d j=0
  · simp [dualForm,show d i=a by omega,show d j= -a by omega]
  simp [dualForm,t _ _ (show d i+d j<0 by omega)]

variable (w : drops d Z)
include w
theorem specialize (m : x∈weight d k) (b : y∈weight d k) :
    pair Q x (Z^k *ᵥ y)=pair (dualForm d Q) (head d k *ᵥ x) ((initial d Z)^k *ᵥ (head d k *ᵥ y)) := by
  have l := movement w b k
  rw [show (k:ℤ)-2*k= -(k:ℤ) by omega] at l
  rw [l.2,leading_form t m l.1]

theorem descends (m : x∈weight d k) (b : y∈weight d k)
    (p' : x∈weight d ((k:ℤ)-1) ∨ y∈weight d ((k:ℤ)-1)) : pair Q x (Z^k *ᵥ y)=0 := by
  rw [specialize t w m b]
  rcases p' with v|v
  · simp [(SchmidScale.lower _ _ _ m).mpr v,pair]
  simp [(SchmidScale.lower _ _ _ b).mpr v,pair]

variable (a : SchmidScale.Limit d Z Q P X Y)
include a
theorem definite (b : x∈Representatives d Z X Y k p) (v : x∉weight d ((k:ℤ)-1)) :
    0<(-1:ℝ)^p • pair Q x (Z^k *ᵥ x) := by
  rw [specialize t w b.1.1 b.1.1]
  exact polarizes a.orbit (locus_mem w a b) (mt (SchmidScale.lower _ _ _ b.1.1).mp v)

theorem distinct {q : ℤ} (b : x∈Representatives d Z X Y k p) (e : y∈Representatives d Z X Y k q)
    (v : p≠q) : pair Q x (Z^k *ᵥ y)=0 := by
  rw [specialize t w b.1.1 e.1.1]
  exact separates a.orbit (locus_mem w a b) (locus_mem w a e) v


end SharpPeriods.SchmidPrimitive
