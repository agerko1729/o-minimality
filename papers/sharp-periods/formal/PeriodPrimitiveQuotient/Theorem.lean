module

public import PeriodPrimitiveQuotient.Pairing

@[expose] public section

/-!
# Canonical rational Hodge structure with the induced filtration and primitive pairing
-/

noncomputable section

namespace SharpPeriods.PrimitiveQuotient

open Function Set Module
open Hodge.Decomposition (HodgeStructure)
open DeligneGeometry (Mixed)
open RationalHodge (conjugate fractions Rational grade graded low)
open MixedSubobjects (ofMixed)
open KashiwaraPrimitive (types cut)
open scoped Classical ComplexOrder
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (Z : Mixed L)
  (K D : Submodule ℂ V) (w : ℤ) (a : ℤ) (n : ℕ)
local notation "R" => grade D K
local notation "π₀" => Submodule.mkQ (low D K)
local notation "H" => ofMixed Z


variable (Q : K →ₗ⋆[ℂ] Dual ℂ K)

/-- Characterization independent of the choice of a linear section. -/
def Realizes (f : V → V → ℂ) (S : HodgeStructure R n) :=
  RationalHodge.Fixes (graded D K L) S.conjugate ∧ S.H=part Z K D w a n ∧
  (∀ p,(⨆ (i : Fin (n+1)) (_ : p≤a+i.val),S.H i)=induced Z K D p) ∧
  (∀ x y:K,S.form (π₀ x) (π₀ y)=f x.val y.val) ∧
  (∀ x∈graded D K L,∀ y∈graded D K L,∃ t:ℚ,S.B x y=(t:ℂ)) ∧
  ∃ m:ℕ,0<m ∧ RationalHodge.IntegralForm (graded D K L) S.B m

variable {Z K D w a n Q}
theorem canonical (v : Input Z K D w a n Q) {f : V → V → ℂ} (t : ∀ x y:K,Q x y=f x.val y.val) :
    ∃! S,Realizes Z K D w a n f S := by
  have u := v.shape.full
  obtain ⟨S,e,j⟩ := PrimitiveHermitian.verified _ _ _ v.data
  have k := e.2.2.2
  refine ⟨S,⟨e.1.symm ▸ RationalHodge.conjugate_mem u,e.2.2.1,?_,?_,k,RationalHodge.denominator u S.B k⟩,?_⟩
  · intro p
    rw [e.2.2.1]
    exact v.shape.filtration p
  · intro x y
    rw [e.2.1,evaluates _ _ _ v.radical,t]
  intro S' w'
  apply j
  refine ⟨(RationalHodge.real_structure u).unique w'.1 (RationalHodge.conjugate_mem u),?_,w'.2.1,w'.2.2.2.2.1⟩
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨s,rfl⟩ := (low D K).mkQ_surjective x
  obtain ⟨z,rfl⟩ := (low D K).mkQ_surjective y
  rw [w'.2.2.2.1,evaluates _ _ _ v.radical,t]

def Claims : Prop := ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (Z : Mixed L)
  (K D : Submodule ℂ V) (w a : ℤ) (n : ℕ) (Q : K →ₗ⋆[ℂ] Dual ℂ K),Input Z K D w a n Q →
  ∀ f : V → V → ℂ,(∀ x y:K,Q x y=f x.val y.val) → ∃! S,Realizes Z K D w a n f S

theorem verified : Claims := fun _ _ _ _ _ _ _ v _ => canonical v


end SharpPeriods.PrimitiveQuotient
