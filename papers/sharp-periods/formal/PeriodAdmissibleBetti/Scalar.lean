module

public import PeriodRelativeBettiMonodromy
public import PeriodAdmissibleScalars

@[expose] public section

/-!
# Coefficients of the rational derived direct image in a common basis
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)


open Module
abbrev Q := Coefficients.stalk P s

theorem representative (v : Q P s) :
    Scalar.includeQ (P.space.pair s) P.degree (Coefficients.fiber P s v) = scalar P s v :=
  Coefficients.representative s v

theorem bases : ∃ (n : ℕ) (b : Basis (Fin n) ℚ (Q P s)) (d : Basis (Fin n) ℂ (V P s)),
    ∀ i,scalar P s (b i)=d i := by
  let _ := finite_fibers P.p P.i P.degree s
  obtain ⟨r,a,d,h⟩ := Scalar.basis (P.space.pair s) P.degree
  let g := (Coefficients.fiber P s).trans (Scalar.identify ℚ (P.space.pair s) P.degree)
  refine ⟨r,a.map g.symm,d,?_⟩
  intro i
  rw [Basis.map_apply,← representative]
  change Scalar.embedding _ _ (g (g.symm (a i))) = d i
  rw [g.apply_symm_apply,(h i).1]

theorem fractions : Set.range (scalar P s) = RationalHodge.fractions (P.lattice.carrier s) := by
  let _ := finite_fibers P.p P.i P.degree s
  ext v
  change _ ↔ ∃ k : ℕ,0<k ∧ k • v ∈ RelativeBetti.lattice (P.space.pair s) P.degree
  rw [← Coefficients.values_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact (Coefficients.atFiber P s x).property
  intro h
  obtain ⟨x,hx⟩ := (Coefficients.atFiber P s).surjective ⟨v,h⟩
  exact ⟨x,congrArg Subtype.val hx⟩


end SharpPeriods.AdmissibleBetti
