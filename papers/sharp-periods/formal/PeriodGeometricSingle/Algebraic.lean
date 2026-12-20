module

public import PeriodGeometricSingle.Section
public import PeriodGeometricStrata.Cycles

@[expose] public section

/-!
# Simultaneous algebraicity of any finite list of transported relative forms
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricSingle

open AlgebraicBundleDiagram AlgebraicBundleSheet Hyperdescent.Single
open Diagram.System Cycles.Chains
open scoped AffineRings Schemes

open GeometricEvaluation
variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R]
  {L : Type} [CommRing L] [Algebra ℂ L] {p : K →ₐ[ℂ] L} {B : Rings L shape}
  (v : AlgebraicBundleBase.Morphism p (rings K R) B) (hv : v.Cartesian)

open CategoryTheory AlgebraicGeometry GeometricDiagram
open scoped AlgebraicGeometry

variable [LocallyOfFiniteType (Schemes.affine K).hom] [LocallyOfFiniteType (Schemes.affine R).hom]
  [Smooth (Schemes.affine L).hom]
  (f : Schemes.affine L ⟶ Schemes.affine K) (hf : Schemes.specMap p = f)
  (s : RelativeBetti.Geometric.Supports (proj K R) (mark R) (range f.left))

open DeRham AlgSphere.Single
variable [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]
  [Algebra.Smooth ℂ L] [∀ i, Algebra.Smooth L (B.R i)]
  (U : Schemes.Regions (fullCover R) (Schemes.cut (⊤ : Ideal R)))
  (S : Emb K) (E : Emb R) {k : ℕ}
  (A : AlgebraicBundleCut.Ready B k) (D : FormalConnection.Flat L (Fin A.r → L))
  (he : Equation A D)
  {b w : ℕ} (Ω : Fin w → Omega K R k) (hΩ : ∀ j,d K R k (Ω j) = 0)

def values : GeometricStrata.Values (proj K R) (mark R) k b w :=
  fun _ y c j => U.period (projection K) (AlgSphere.Single.actual U K S) (identify U K k (ofForm (Ω j) (hΩ j))) y c

include E in
theorem algebraic [QuasiCompact f.left] (V : AlgebraicBundle.Locus.Domain (Schemes.affine K) b)
    (hV : AlgebraicBundle.Locus.Semialgebraic V) :
    let M := (comparisonLink v hv f hf s k).image A D he
    M.Algebraic (GeometricStrata.restrict V f)
      (GeometricStrata.reading (proj K R) (mark R) k f s (values U S Ω hΩ)) := by
  let M := (comparisonLink v hv f hf s k).image A D he
  let σ : Fin w → Γ(M.M,⊤) := fun j => section_ v A (Ω j) (hΩ j)
  have eq : GeometricStrata.reading (proj K R) (mark R) k f s (values (b := b) U S Ω hΩ) =
      M.sections σ := by
    funext t x a j
    exact section_period v hv f hf s U S E A D he (Ω j) (hΩ j) x a
  rw [eq]
  exact M.global (GeometricStrata.semi V f hV) σ

end SharpPeriods.GeometricSingle
