module

public import PeriodMarkedLattice
public import PeriodRegularSections.Theorem

@[expose] public section

/-!
# Coordinate changes in an ordered two-step basis
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


abbrev Slots (r m n : ℕ) := Fin r ≃ Fin m ⊕ Fin n
open BoundaryLattice (Sq)
open MarkedLattice (Grid entries)
variable {R : Type} [CommRing R] {r : ℕ} (e : Slots r m n) (A B : Grid R m n)
def lower : Sq R r := fun i j => entries A (e i) (e j)
def step := 1+lower e A

theorem lower_mul : lower e A * lower e B=0 := by
  ext i j
  change (∑ k,lower e A i k*lower e B k j)=0
  apply Finset.sum_eq_zero
  intro k _
  unfold lower
  cases e k <;> cases e i <;> cases e j <;> simp [entries]

@[simp] theorem lower_zero : lower e (0 : Grid R m n)=0 := by
  ext i j
  unfold lower
  cases e i <;> cases e j <;> rfl

theorem scaled (w : R) : lower e (w • A)=w • lower e A := by
  ext i j
  simp only [Matrix.smul_apply,lower]
  cases e i <;> cases e j <;> simp [entries]

theorem add : lower e (A+B)=lower e A+lower e B := by
  ext i j
  simp only [Matrix.add_apply,lower]
  cases e i <;> cases e j <;> simp [entries]

theorem step_add : step e (A+B)=step e A * step e B := by
  rw [step,step,step,add,add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,lower_mul]
  abel

@[simp] theorem step_zero : step e (0 : Grid R m n)=1 := by simp [step]

theorem unit : IsUnit (step e A) := by
  refine ⟨⟨step e A,step e (-A),?_,?_⟩,rfl⟩ <;> simp [← step_add]

theorem action (X : Sq R r) (t : Fin m ⊕ Fin n) (j : Fin r) :
    (step e A*X) (e.symm t) j=X (e.symm t) j+
      Sum.elim (fun _ => 0) (fun i => ∑ k,A i k*X (e.symm (.inl k)) j) t := by
  rw [step,add_mul,one_mul,Matrix.add_apply,Matrix.mul_apply,← e.symm.sum_comp,Fintype.sum_sum_type]
  cases t <;> simp [lower,entries]


end SharpPeriods.LogarithmicRows
