module

public import PeriodRelativeBettiStrata.Affine

@[expose] public section

/-!
# Families over the complex line outside finitely many values
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval
open scoped Classical AffineRings

variable {A : Type} [CommRing A] [Algebra ℂ A]

def coordinate (t : A) (x : Pt A) := x t

def atScalar (z : ℂ) : Pt (Polynomial ℂ) := Polynomial.aeval z

theorem scalar_continuous : Continuous atScalar := by
  apply (AffineRings.continuous_iff _).mpr
  intro p
  simpa only [atScalar,Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id] using p.continuous

theorem outside (T : Finset (Polynomial ℂ)) {x y : ℂ}
    (hx : x ∉ T.biUnion Motion.roots) (hy : y ∉ T.biUnion Motion.roots) :
    Same T (atScalar x) (atScalar y) := by
  intro p hp
  by_cases h : p = 0
  · simp [h]
  have hm (z) (hz : z ∉ T.biUnion Motion.roots) : atScalar z p ≠ 0 := by
    intro e
    refine hz (Finset.mem_biUnion.mpr ⟨p,hp,(Motion.mem_roots h z).mpr ?_⟩)
    simpa [atScalar] using e
  exact iff_of_false (hm x hx) (hm y hy)

def Good (t : A) (w : Finset A) (D : Finset ℂ) := ∀ (B : Type) [MetricSpace B]
  (a : B × I → ℂ), Continuous a → (∀ p, a p ∉ D) → ∃ F : Isotopy (coordinate t) a, Preserves w F

theorem Good.enlarge {t : A} {w : Finset A} {D D' : Finset ℂ} (h : Good t w D)
    (hD : D ⊆ D') : Good t w D' := fun B _ a ha h' => h B a ha (fun p e => h' p (hD e))

/-- Outside finitely many points of the complex line all homotopies
with metrizable parameters lift by jointly continuous homeomorphisms
of the entire fibers, preserving every chosen zero locus. -/
theorem generic_line [Algebra.FiniteType ℂ A] (t : A) (w : Finset A) : ∃ D, Good t w D := by
  obtain ⟨T,hT⟩ := fiber_motion (fun _ : Unit => t) (fun _ => Polynomial.X)
    (coordinate t) atScalar (by simp [coordinate,atScalar]) w
  exact ⟨T.biUnion Motion.roots,fun B _ a ha he =>
    hT B a (scalar_continuous.comp ha) fun p q => outside T (he p) (he q)⟩

end SharpPeriods.RelativeBetti.Strata
