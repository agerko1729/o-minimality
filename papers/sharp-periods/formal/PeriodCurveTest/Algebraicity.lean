module

public import PeriodCurveTest.Embedding
public import PeriodCurveTest.Arc
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

/-!
# Polynomial equations of the meromorphic functions on a curve disc
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter DiscGerm Polynomial IntermediateField

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem Trait.equation (T : Trait ℂ R L) (x : L) :
    ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧
      p.eval₂ (aeval (algebraMap R L T.t)).toRingHom x = 0 := by
  let y := algebraMap R L T.t
  let A := Polynomial ℂ
  let F := adjoin ℂ {y}
  let : Algebra A F := simpleAlgebra y
  let : Algebra A L := (aeval y).toRingHom.toAlgebra
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (aeval_algHom_apply F.val (variableOf y))
  let : IsFractionRing A F := simple_fraction (transcendental T.prime.ne_zero T.prime.not_isUnit)
  let : Module.Finite F L := T.finite
  exact (IsFractionRing.isAlgebraic_iff A F L).mpr (Algebra.IsAlgebraic.isAlgebraic x)

theorem DiscGerm.Rep.polynomial {S : Type} [CommRing S] (a : S →+* K) (b : ℂ → (S →+* ℂ))
    (h : ∀ c, Rep (a c) (fun z => b z c)) {x : K} {f : ℂ → ℂ} (hx : Rep x f) (p : Polynomial S) :
    Rep (p.eval₂ a x) (fun z => p.eval₂ (b z) (f z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | monomial n c => simp only [eval₂_monomial]; exact (h c).mul (hx.pow n)

theorem Expansion.algebraic {T : Trait ℂ R L} (V : Expansion T) {x : L} {f : ℂ → ℂ}
    (hx : Rep (V.field x) f) : ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), p.eval₂ (evalRingHom z) (f z) = 0 := by
  let t := algebraMap R L T.t
  let a : Polynomial ℂ →+* L := (aeval t).toRingHom
  have hs (c : ℂ) : Rep ((V.field.comp (algebraMap ℂ L)) c) (fun _ => c) := by
    rw [RingHom.comp_apply,V.constant_eq]
    exact Rep.const c
  have ht : Rep (V.field t) (fun z => z) := by rw [V.variable_eq];exact Rep.parameter
  have hu (p : Polynomial ℂ) : Rep ((V.field.comp a) p) (fun z => evalRingHom z p) := by
    change Rep (V.field (p.eval₂ (algebraMap ℂ L) t)) (fun z => p.eval₂ (RingHom.id ℂ) z)
    rw [hom_eval₂]
    exact Rep.polynomial _ (fun _ => RingHom.id ℂ) hs ht p
  obtain ⟨p,hp,he⟩ := T.equation x
  have hd := Rep.polynomial _ evalRingHom hu hx p
  refine ⟨p,hp,hd.eq Rep.zero ?_⟩
  rw [← hom_eval₂,show p.eval₂ a x = 0 from he,map_zero]

end SharpPeriods.CurveTest
