module

public import PeriodMarkedLine.Lattice

@[expose] public section

/-!
# Singular Betti and logarithmic bases of a marked line
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)

open PathCocycles (Arc)
open PuncturePeriods (Radius turn pole)
variable {a b} (h : Distinct a b)
structure Result (s : Cuts h) : Prop where
  rank : Module.finrank ℂ (V a b)=m+n
  integral : ∀ i,s.integers i=s.cycle ℤ i ∧ s.betti i=s.cycle ℂ i ∧
    RelativeBetti.inc (pair a b) 1 (s.integers i)=s.betti i
  coordinates : ∀ i,basis h i=forms h i ∧ s.betti.dualBasis i=s.dual i
  lattice : ∀ x : V a b,x∈RelativeBetti.lattice (pair a b) 1 ↔ ∀ i,∃ c : ℤ,(c:ℂ)=x (s.betti i)
  marked : ∀ i j,eta h i (s.cycle ℂ (.inl j))=if i=j then 1 else 0
  left : ∀ j i,eta h j (s.cycle ℂ (.inr i))=0
  circles : ∀ i k,omega h i (s.cycle ℂ (.inr k))=if i=k then turn else 0
  logarithms : ∀ j i,omega h i (s.cycle ℂ (.inl j))=s.logs j i ∧
    Complex.exp (s.logs j i)=(b j.succ-a i)/(b 0-a i)
  changes : ∀ (t : Cuts h) j i,∃ k : ℤ,s.logs j i=t.logs j i+(k:ℂ)*turn

theorem result (s : Cuts h) : Result h s :=
  ⟨rank h,fun i => ⟨s.integers_apply i,s.betti_apply i,s.inc i⟩,fun i => ⟨basis_apply h i,s.dual_eq i⟩,
    s.lattice_iff,s.eta_ray,s.eta_loop,s.omega_loop,fun j i => ⟨s.omega_ray i j,s.exp_logs j i⟩,s.changes⟩

structure Claims : Prop where
  periods : ∀ {n m : ℕ} {a : Fin n → ℂ} {b : Fin (m+1) → ℂ} (h : Distinct a b),
    Nonempty (Cuts h) ∧ ∀ s : Cuts h,Result h s

theorem verified : Claims := ⟨fun h => ⟨⟨cuts h⟩,result h⟩⟩


end SharpPeriods.MarkedLine
