module

public import PeriodSpecializationBoundary.Puncture
public import PeriodSpecializationFree.Theorem
public import PeriodSpecializationHolonomic.Finite

@[expose] public section

/-!
# Ordinary free locus of a holonomic algebraic differential module
-/

namespace SharpPeriods.SpecializationHolonomic

open Function SpecializationModules SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Generic freeness from the dimension of the characteristic variety
-/

section Basis

open SpecializationFree SpecializationBoundary

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ} (F : Frame ℂ A (Fin n)) (P : Differential A)

theorem free_on [Algebra.Smooth ℂ A] [IsDomain A] (h : Holonomic F P) :
    ∃ a : A, a ≠ 0 ∧ BasisOn a P.sections := by
  obtain ⟨a,ha,he⟩ := finite_on F P h
  exact full_basis ha he

theorem localized {a : A} (h : BasisOn a P.sections) (Q : Differential (Open a))
    (hp : Pullback (into a) P Q) : ∃ r, Nonempty (Module.Basis (Fin r) (Open a) Q.sections) := by
  let : Module A Q.sections := Module.compHom Q.sections (algebraMap A (Open a))
  have : IsScalarTower A (Open a) Q.sections := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨H⟩ := canonical hp
  exact h.localized H.map H.base

end Basis

/-!
## A good filtration supplies finite differential generators
-/

section Generators

open SpecializationFree

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {n : ℕ} (d : Fin n → N →+ N)
  (G : Good A (fun i => d i))

include G in
theorem Good.differential : Generated A d := by
  obtain ⟨p,hp⟩ := G.generation
  obtain ⟨k,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (G.finite p)
  refine ⟨k,v,fun P h₀ h₁ => top_unique ?_⟩
  have hmin : G.F p ≤ P := by
    rw [← hv,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact h₀ i
  have h (j : ℕ) : generated A (fun i => d i) (G.F p) j ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,_,x,hx,rfl⟩
    have he (u : List (Fin n)) : word (fun i => d i) u x ∈ P := by
      induction u with
      | nil => exact hmin hx
      | cons i u ih => exact h₁ i ih
    exact he w
  intro x _
  obtain ⟨q,hq⟩ := G.exhaustive x
  exact h (q-p).toNat (hp _ (G.increasing (by omega : q ≤ p+↑(q-p).toNat) hq))

end Generators

/-!
## Ordinary free locus of a holonomic algebraic differential module
-/

section Proof

open SpecializationBoundary SpecializationFree

structure Claims : Prop where
  ordinary : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [IsDomain A] (n : ℕ)
    (F : Frame ℂ A (Fin n)) (P : Differential A), Holonomic F P →
      ∃ a : A, a ≠ 0 ∧ BasisOn a P.sections ∧ ∀ Q : Differential (Open a), Pullback (into a) P Q →
        ∃ r, Nonempty (Module.Basis (Fin r) (Open a) Q.sections)
  generation : ∀ (A N : Type) [CommRing A] [AddCommGroup N] [Module A N] (n : ℕ)
    (d : Fin n → N →+ N), Good A (fun i => d i) → Generated A d

theorem verified : Claims where
  ordinary _ _ _ _ _ _ F P h := by
    obtain ⟨a,ha,hb⟩ := free_on F P h
    exact ⟨a,ha,hb,localized P hb⟩
  generation _ _ _ _ _ _ d G := Good.differential d G

end Proof

end
end SharpPeriods.SpecializationHolonomic
