module

public import PeriodPureProjective.Cover
public import PeriodPureBott
public import PeriodPureTwoRows.Dimensions

@[expose] public section

/-! # Diagonal Hodge numbers and de Rham ranks in every degree of projective space. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProjective
open Schemes Koszul SmoothProj
variable {m : ℕ}
open PureGraded PureDegeneration PureForms
attribute [local instance] ring alg tower PureBott.addZ PureBott.modZ
attribute [local instance] rowGroup rowModule kernelAdd kernelModule PureCoordinates.kerGroup PureCoordinates.kerMod

abbrev axes (m : ℕ) := PureTwists.q (Fin m)
abbrev Charts (A : AlgebraicPairs.Covering m ℂ) :=
  PureCoordinates.Presentation A (chart (axes m)) (restrict (axes m))
variable (A : AlgebraicPairs.Covering m ℂ) [∀i,Algebra ℂ (A.ring i)] [PureCoordinates.Compatible A]
abbrev system := PureCoordinates.system A

def model (G : Charts A) (n : ℕ) : PureCoordinates.Model A n (PureBott.forms (ι:=Fin m) n) :=
  PureCoordinates.Presentation.model n _ G (fun _ => LinearEquiv.refl ℂ _) (fun _ _ => rfl)

variable (G : Charts A)
include G

theorem off (k n : ℕ) (e : 2*n ≠ k ∨ m≤n) : RowExact (system A) k n := by
  by_cases h : m≤n
  · exact (model A G n).vanishes k (fun j => PureEuler.vanish j n (by simpa))
  obtain ⟨v,hv⟩ := PureBott.generator (ι:=Fin m) n (by simpa using (Nat.lt_of_not_ge h))
  exact (model A G n).off k hv (by omega)

theorem tate : Tate (system A) := (PureDegeneration.verified.forms _).tate
  (fun k n h => off A G k n (Or.inl h))

theorem one (n : ℕ) (h : n<m) : Nonempty (ℂ ≃ₗ[ℂ] Horizontal (system A) (2*n) n) := by
  obtain ⟨v,hv⟩ := PureBott.generator (ι:=Fin m) n (by simpa)
  rw [two_mul]
  exact (model A G n).line hv

def entry (m k n : ℕ) := if 2*n=k ∧ n<m then 1 else 0
theorem rows (k n : ℕ) : PureTwoRows.Size (Horizontal (system A) k n) (entry m k n) := by
  unfold entry
  split
  · rename_i h
    obtain ⟨rfl,hn⟩ := h
    obtain ⟨e⟩ := one A G n hn
    exact ⟨e.finiteDimensional,e.finrank_eq.symm.trans (Module.finrank_self _)⟩
  have := (PureTwoRows.vanishing (system A) k n).mp (off A G k n (by omega))
  exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩

end SharpPeriods.PureProjective
namespace SharpPeriods.PureProjective
open PureGraded PureDegeneration PureForms
attribute [local instance] ring alg tower rowGroup rowModule kernelAdd kernelModule
variable {m : ℕ}

def number (m k : ℕ) := if k%2=0 ∧ k<2*m then 1 else 0

theorem sum (m k : ℕ) : ∑ n ∈ Finset.range (k+1),entry m k n = number m k := by
  rw [Finset.sum_eq_single (k/2)]
  · unfold entry number
    split <;> split <;> omega
  · intro n _ h
    exact ite_eq_right (by omega)
  simp only [Finset.mem_range]
  omega

theorem counts (A : AlgebraicPairs.Covering m ℂ) [∀i,Algebra ℂ (A.ring i)]
    [PureCoordinates.Compatible A] (G : Charts A) (k : ℕ) :
    PureTwoRows.Size ((system A).H k) (number m k) := by
  have t := (tate A G).strict
  have := from_rows (system A) k t fun n => (rows A G k n).finite
  refine ⟨inferInstance,?_⟩
  rw [total (system A) k t,←sum]
  exact Finset.sum_congr rfl fun n _ => (rows A G k n).rank
end SharpPeriods.PureProjective
