module

public import PeriodGeometricSingle.Actual

@[expose] public section

/-!
# The intrinsic scheme and smooth diagram pairings agree on every fiber class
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
  (v : AlgebraicBundleBase.Morphism x (rings K R) B)
open DeRham AlgSphere.Single
variable [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (U : Schemes.Regions (fullCover R) (Schemes.cut (⊤ : Ideal R)))
  (S : Emb K) (E : Emb R) (F : B.Presentation) {k : ℕ}
  (ω : Omega K R k) (hω : d K R k ω = 0)

include E in
theorem pairing (hg : ∀ t, (v.map 0) (algebraMap K R t) = algebraMap ℂ (B.R 0) (x t))
    (w : B.absolute.Z) (hw : w.val 0 k = (GeometricEvaluation.lift x (v.map 0) hg).pull k ω)
    (c : B.space.Betti k) :
    U.period (projection K) (AlgSphere.Single.actual U K S) (identify U K k (ofForm ω hω))
        (Schemes.specMap x) (onCycles v k c) =
      B.read F k (B.absolute.cls w) c := by
  obtain ⟨z,hz,h,rfl⟩ := represented B F k c
  rw [integral B F k _ _ hz w,hw]
  exact actual_period S E (F 0) x (v.map 0) hg U ω hω z
    ((cycle_iff z).mpr h) hz (Schemes.specMap x) (Schemes.affineEquiv.left_inv _) (place v)
    (inclusion v) _ (representative v k z h)

end SharpPeriods.GeometricSingle
