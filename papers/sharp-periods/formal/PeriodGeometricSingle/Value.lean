module

public import PeriodGeometricSingle.Place

@[expose] public section

/-!
# The intrinsic period is a regular section in a smooth diagram basis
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
  (v : AlgebraicBundleBase.Morphism p (rings K R) B) (u : Pt L)
open DeRham AlgSphere.Single
variable [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]
  [Algebra.Smooth ℂ L] [∀ i, Algebra.Smooth L (B.R i)]
  (U : Schemes.Regions (fullCover R) (Schemes.cut (⊤ : Ideal R)))
  (S : Emb K) (E : Emb R) {k : ℕ}
  (ω : Omega K R k) (hω : d K R k ω = 0) (A : AlgebraicBundleCut.Ready B k)

include E in
theorem value (c : (B.bundle.fiber u).Betti k) :
    U.period (projection K) (AlgSphere.Single.actual U K S) (identify U K k (ofForm ω hω))
        (Schemes.specMap (u.comp p)) (linear K R k _ ((v.fiber u).betti k c)) =
      A.value u (v.coho k (deRhamClass ω hω)) c := by
  let t := A.atPoint u
  let z := t.order.symm c
  have hc : t.map.place.betti k z = c := t.order.apply_symm_apply c
  have he := comparison (v.comp t.map) U S E t.presentation ω hω z
  rw [v.homology] at he
  have ht : onCycles (v.comp t.map) k z = linear K R k (u.comp p) ((v.fiber u).betti k c) := by
    apply congrArg (linear K R k (u.comp p))
    exact (placed v u t.map k z).trans (congrArg ((v.fiber u).betti k) hc)
  rw [ht] at he
  exact he

end SharpPeriods.GeometricSingle
