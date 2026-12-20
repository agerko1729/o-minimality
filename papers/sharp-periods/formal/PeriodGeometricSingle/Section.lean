module

public import PeriodGeometricSingle.Link

@[expose] public section

/-!
# The intrinsic cohomology class defines an algebraic section of the comparison bundle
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

abbrev pair (k : ℕ) := GeometricStrata.change (proj K R) (mark R) k f s

abbrev comparisonLink (k : ℕ) := (link k v hv f hf).changed s

open DeRham AlgSphere.Single
variable [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]
  [Algebra.Smooth ℂ L] [∀ i, Algebra.Smooth L (B.R i)]
  (U : Schemes.Regions (fullCover R) (Schemes.cut (⊤ : Ideal R)))
  (S : Emb K) (E : Emb R) {k : ℕ}
  (A : AlgebraicBundleCut.Ready B k) (D : FormalConnection.Flat L (Fin A.r → L))
  (he : Equation A D) (ω : Omega K R k) (hω : d K R k ω = 0)

def section_ := FreeConnection.section_ (GeometricDiagram.section_ A (v.coho k (deRhamClass ω hω)))

include E in
theorem section_period (x : Schemes.Point (Schemes.affine L)) (b : (pair f s k).cycles x) :
    U.period (projection K) (AlgSphere.Single.actual U K S) (identify U K k (ofForm ω hω))
        (Schemes.along f x) (Schemes.rebase (proj K R) (mark R) k f x b) =
      ((comparisonLink v hv f hf s k).image A D he).period (section_ v A ω hω) x b := by
  let a := fun y c => U.period (projection K) (AlgSphere.Single.actual U K S) (identify U K k (ofForm ω hω)) y c
  let J := link k v hv f hf
  let T := comparisonLink v hv f hf s k
  let u := FreeConnection.read x
  let c := (T.point x).symm b
  have h : T.point x c = b := (T.point x).apply_symm_apply b
  have h₁ := J.evaluation s a x c
  have h₂ := evaluation k v hv f hf a u c
  have h₃ := value v u U S E ω hω A c
  have h₄ := T.period A D he (v.coho k (deRhamClass ω hω)) x b
  exact (congrArg (fun z => a _ (GeometricStrata.lin (proj K R) (mark R) k f x z)) h.symm).trans
    (h₁.trans (h₂.trans (h₃.trans h₄.symm)))

end SharpPeriods.GeometricSingle
