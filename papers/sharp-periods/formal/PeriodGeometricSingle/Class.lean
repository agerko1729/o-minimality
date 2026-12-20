module

public import PeriodGeometricSingle.Pair
public import PeriodGeometricSingle.Form

@[expose] public section

/-!
# Base change of a graded class computes the ordinary affine period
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
  [Algebra K R] [IsScalarTower ℂ K R] {x : Pt K} {B : Rings ℂ shape}
  (v : AlgebraicBundleBase.Morphism x (rings K R) B.abs)
open DeRham AlgSphere.Single
variable [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (U : Schemes.Regions (fullCover R) (Schemes.cut (⊤ : Ideal R)))
  (S : Emb K) (E : Emb R) (F : B.Presentation) {k : ℕ}
  (ω : Omega K R k) (hω : d K R k ω = 0)

include E in
theorem comparison (c : B.space.Betti k) :
    U.period (projection K) (AlgSphere.Single.actual U K S) (identify U K k (ofForm ω hω))
        (Schemes.specMap x) (onCycles v k c) =
      B.pair F k (v.coho k (deRhamClass ω hω)) c := by
  let w : B.absolute.Z := ⟨v.rel.f (form ω),v.rel.cycle _ (closed ω hω)⟩
  have hw : w.val 0 k = (GeometricEvaluation.lift x (v.map 0) (v.base 0)).pull k ω := by
    change (v.lift 0).pull k (form ω 0 k) = _
    rw [here]
    rfl
  exact pairing v U S E F ω hω (v.base 0) w hw c

end SharpPeriods.GeometricSingle
