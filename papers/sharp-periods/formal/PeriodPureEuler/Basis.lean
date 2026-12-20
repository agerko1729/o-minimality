module

public import PeriodPureTwists
public import PeriodPureCurve.Differentials
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-! # Coordinate bases of differential forms on homogeneous localizations. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists
variable {ι : Type} (S : Face ι)

def frame : Module.Basis ι (D S) (One ℂ (D S)) :=
  Module.Basis.ofIsLocalizedModule (D S) (Submonoid.powers (J S))
    (KaehlerDifferential.map ℂ ℂ (B ι) (D S)) (KaehlerDifferential.mvPolynomialBasis ℂ ι)

theorem frame_at (i : ι) : frame S i = KaehlerDifferential.D ℂ (D S) (X S i) := by
  rw [frame,Module.Basis.ofIsLocalizedModule_apply,KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.map_D]

abbrev Term (ι : Type) (n : ℕ) := ↥(Set.powersetCard ι n)
abbrev A (n : ℕ) := Omega ℂ (D S) n
abbrev R (n : ℕ) := Omega ℂ (U S) n
abbrev dx {n : ℕ} (v : Fin n → ι) : A S n := symbol ℂ (X S ∘ v)

theorem beyond [Fintype ι] {n : ℕ} (h : Fintype.card ι < n) : Subsingleton (A S n) := by
  have s := exteriorPower.subsingleton_of_span_eq_top_of_card_lt (frame S) (frame S).span_eq n
    (by rwa [Nat.card_eq_fintype_card])
  exact ⟨fun _ _ => (exterior ℂ (D S) n).injective (s.elim _ _)⟩

variable [LinearOrder ι]
abbrev order {n} (t : Term ι n) : Fin n → ι := Set.powersetCard.ofFinEmbEquiv.symm t
def basis (n : ℕ) : Module.Basis (Term ι n) (D S) (A S n) :=
  ((frame S).exteriorPower n).map (exterior ℂ (D S) n).symm

theorem basis_at (n : ℕ) (t : Term ι n) : basis S n t = dx S (order t) := by
  apply (exterior ℂ (D S) n).injective
  rw [basis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,exteriorPower.basis_apply,
      dx,exterior_symbol]
  exact congrArg (exteriorPower.ιMulti (D S) n) (funext fun i => frame_at S (order t i))

theorem sort {n : ℕ} (v : Fin n → ι) (h : Injective v) :
    ∃t : Term ι n, ∃σ : Equiv.Perm (Fin n), order t ∘ σ = v := by
  let f := Finset.univ.image v
  have c : f.card = n := (Finset.card_image_of_injective _ h).trans (Finset.card_fin n)
  let g : Fin n ≃ f := (Equiv.ofInjective v h).trans (Set.equivOfEq Fintype.coe_image_univ.symm)
  let e := (f.orderIsoOfFin c).toEquiv
  refine ⟨⟨f,c⟩,g.trans e.symm,funext fun i => ?_⟩
  change (e (e.symm (g i))).val = v i
  rw [e.apply_symm_apply]
  rfl

theorem ordered {n : ℕ} (v : Fin n → ι) :
    dx S v = 0 ∨ ∃(t : Term ι n) (z : ℤ), dx S v = z • basis S n t := by
  by_cases h : Injective v
  · obtain ⟨t,σ,rfl⟩ := sort v h
    right
    refine ⟨t,σ.sign,?_⟩
    apply (exterior ℂ (D S) n).injective
    rw [map_zsmul (exterior ℂ (D S) n),basis_at]
    simp only [dx,exterior_symbol]
    exact (exteriorPower.ιMulti (D S) n).map_perm
      (KaehlerDifferential.D ℂ (D S) ∘ X S ∘ order t) σ
  left
  apply (exterior ℂ (D S) n).injective
  rw [map_zero,dx,exterior_symbol]
  exact AlternatingMap.map_eq_zero_of_not_injective _ _ fun e => h (e.of_comp.of_comp)

end SharpPeriods.PureEuler
