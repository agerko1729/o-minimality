module

public import PeriodSchemes.Local
public import PeriodHomotopy

@[expose] public section

/-!
# Intrinsic Hartshorne–de Rham periods of an algebraic scheme pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

namespace Regions

variable {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} (A : Regions C f)
  {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (p : X ⟶ affine K)

abbrev Cohomology (k : ℕ) := Homotopy.Cohomology (A.covering p) k

variable (E : AffineRings.Layout (A.covering p).cochains) {k : ℕ} (z : A.Cohomology p k)

/-- The relative Betti pairing of the completed algebraic
class. Polynomial ambient spaces are constructed canonically. -/
def pairing : Cycles.Pairing E.base.dim (Point X) :=
  Homotopy.pairing (A.atlas p E univ) z

def period (s : Point (affine K)) : betti p f s k →ₗ[ℂ] ℂ :=
  ((A.pairing p E z).value (atSlot s E.base)).comp (bettiIso p s f E.base k).hom.hom

theorem period_eq (s : Point (affine K)) (v : betti p f s k) :
    A.period p E z s v = (A.pairing p E z).value (atSlot s E.base) (bettiEquiv p s f E.base k v) := rfl

theorem bounded : ∃ d, AlgebraicPairs.Bounded univ (A.pairing p E z) d :=
  Homotopy.bounded _ _

def ambient := (Embeddings.generators (A.covering p)).atlas (A.atlas p E univ)

def Integrates (s : Point (affine K)) (v : betti p f s k →ₗ[ℂ] ℂ) : Prop :=
  (A.ambient p E).Integrates z (mem_univ (atSlot s E.base)) (v.comp (bettiIso p s f E.base k).inv.hom)

theorem integrates (s : Point (affine K)) : A.Integrates p E z s (A.period p E z s) := by
  have he : (A.period p E z s).comp (bettiIso p s f E.base k).inv.hom =
      (A.pairing p E z).value (atSlot s E.base) := by
    apply LinearMap.ext
    intro x
    exact congrArg ((A.pairing p E z).value _) ((bettiEquiv p s f E.base k).apply_symm_apply x)
  unfold Integrates
  rw [he]
  exact (A.ambient p E).integrates _ _

/-- Equality with the integrals on all tame representatives
characterizes the functional on ordinary singular homology. -/
theorem unique (s : Point (affine K)) : ∃! v, A.Integrates p E z s v := by
  refine ⟨_,A.integrates p E z s,fun v hv => LinearMap.ext (fun c => ?_)⟩
  have he := ((A.ambient p E).unique z (mem_univ (atSlot s E.base))).unique hv (A.integrates p E z s)
  have hc := DFunLike.congr_fun he (bettiEquiv p s f E.base k c)
  let t := bettiEquiv p s f E.base k
  change v (t.symm (t c)) = A.period p E z s (t.symm (t c)) at hc
  simpa only [Equiv.symm_apply_apply] using hc

end Regions
end SharpPeriods.Schemes
