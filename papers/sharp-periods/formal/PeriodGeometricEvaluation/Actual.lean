module

public import PeriodGeometricEvaluation.Period

@[expose] public section

/-!
# Evaluation in the actual relative homology of the categorical fiber
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricEvaluation

open AlgSphere.Single AlgebraicBundleSheet DeRham Hartshorne
open Cycles Cycles.Chains
open scoped Schemes AffineRings

variable {K R A : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] [CommRing A] [Algebra ℂ A]
  (S : Emb K) (E : Emb R) (F : Emb A) (x : Pt K)
  (g : R →ₐ[ℂ] A) (eq : ∀ b, g (algebraMap K R b) = algebraMap ℂ A (x b))
  {k : ℕ}

variable (U : Schemes.Regions (fullCover R) (Schemes.cut (⊤ : Ideal R)))

variable [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (ω : Omega K R k) (hω : d K R k ω = 0)
  (z : Chain (Pt A) k) (hc : Cycle z) (hz : z ∈ supports (tame (AlgebraicBundleSheet.frame F).map k))
  (s : Schemes.Point (Schemes.affine K)) (hs : Schemes.algebraMapOf s = x)
  (m : C(Pt A,Schemes.Point (Schemes.fiber (projection (R := R) K) s)))
  (hm : ∀ y, Schemes.along (Schemes.inclusion (projection K) s) (m y) = Schemes.specMap (y.comp g))
  (b : Schemes.betti (projection K) (Schemes.cut (⊤ : Ideal R)) s k)

include E hc hz hs hm in
theorem actual_period (hb : Represents _ k (mapping m k z) b) :
    U.period (projection K) (actual U K S) (identify U K k (ofForm ω hω)) s b =
      moment F ((lift x g eq).pull k ω) z := by
  subst x
  apply period S E F _ g eq U ω hω z hc hz s rfl b
  let e := Schemes.pairIso (projection K) s (Schemes.cut (⊤ : Ideal R)) S
  have h := hb.map e.hom
  have ht : (underlying e.hom).comp m = mapSlot S E _ g eq U := by
    apply ContinuousMap.ext
    intro y
    exact Subtype.ext ((hm y).trans (chart_value S E _ g eq U y).symm)
  rw [← mapping_comp,ht] at h
  exact h

end SharpPeriods.GeometricEvaluation
