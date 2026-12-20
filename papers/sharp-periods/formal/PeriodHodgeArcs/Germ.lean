module

public import PeriodHodgeCurves

@[expose] public section

/-!
# Rational functions and generic nonvanishing along a curve
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)

theorem inv_sphere {f : ℂ → ℂ} (h : Sphere f) : Sphere (fun z => f z⁻¹) := by
  refine ⟨fun z => pull (extension.mpr h) analyticAt_id.meromorphicAt.inv inv_injective,?_⟩
  simpa only [inv_inv] using h.1 0

theorem translate {f : ℂ → ℂ} (h : Sphere f) (u : ℂ) : Sphere (fun z => f (z+u)) := by
  have hi : Injective (fun z : ℂ => z+u) := fun _ _ e => add_right_cancel e
  exact ⟨fun z => pull (extension.mpr h) (analyticAt_id.add analyticAt_const).meromorphicAt hi,
    pull (extension.mpr h) (analyticAt_id.meromorphicAt.inv.add analyticAt_const.meromorphicAt)
      (hi.comp inv_injective)⟩

theorem away {f : ℂ → ℂ} (h : Sphere f) {z : ℂ} (hc : ContinuousAt f z) (hn : f z ≠ 0) :
    ∀ᶠ w in cofinite,f w ≠ 0 := by
  obtain ⟨p,q,hq,he⟩ := extension.mpr h
  have neq (s : Polynomial ℂ) (hs : s ≠ 0) : ∀ᶠ w in cofinite,s.eval w ≠ 0 := by
    simpa only [Multiset.mem_toFinset,Polynomial.mem_roots hs,Polynomial.IsRoot] using s.roots.toFinset.eventually_cofinite_notMem
  have hp : p ≠ 0 := by
    obtain ⟨w,a,b⟩ := (((neq q hq).filter_mono (nhdsNE_le_cofinite z)).and
      ((hc.eventually_ne hn).filter_mono nhdsWithin_le_nhds)).exists
    exact fun e => mul_ne_zero a b ((he w).trans (by rw [e,Polynomial.eval_zero]))
  exact (neq p hp).mono fun w e u => e (by rw [← he,u,mul_zero])

def vector (a : R) (z : ℂ) := T.coeff (fun x => x a) (γ z)

structure Curve : Prop where
  inside : ∀ᶠ z in cofinite,γ z ∈ principal T.H
  sphere : ∀ a i,Sphere (fun z => vector T γ a z i)
  center : ∃ z,γ z ∈ principal T.H ∧ ∀ a i,ContinuousAt (fun z => vector T γ a z i) z

end SharpPeriods.HodgeArcs
