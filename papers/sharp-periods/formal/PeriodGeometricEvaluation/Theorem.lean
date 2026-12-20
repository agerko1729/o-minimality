module

public import PeriodGeometricEvaluation.Actual
public import PeriodGeometricEvaluation.Tame
public import PeriodGeometricEvaluation.Evaluate

@[expose] public section

/-!
# Comparison by ordinary integration
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricEvaluation

open AlgSphere.Single AlgebraicBundleSheet DeRham Hartshorne
open Cycles Cycles.Chains
open scoped Schemes AffineRings

structure Claims : Prop where
  diagram : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : AlgebraicBundleDiagram.Rings K G) (E : S.Presentation) (k : ℕ)
    (v : S.absolute.Z) (x : S.space.cycles k), Tame S E x.val →
    S.read E k (S.absolute.cls v) (S.space.classOf k x) = (integrals S E v.val).total k x.val
  fiber : ∀ {K R A : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
    [Algebra K R] [IsScalarTower ℂ K R] [CommRing A] [Algebra ℂ A]
    (S : Emb K) (_ : Emb R) (F : Emb A) (x : Pt K)
    (g : R →ₐ[ℂ] A) (eq : ∀ b, g (algebraMap K R b) = algebraMap ℂ A (x b))
    {k : ℕ}
    (U : Schemes.Regions (fullCover R) (Schemes.cut (⊤ : Ideal R)))
    [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]
    (ω : Omega K R k) (hω : d K R k ω = 0)
    (z : Chain (Pt A) k) (_ : Cycle z) (_ : z ∈ supports (tame (AlgebraicBundleSheet.frame F).map k))
    (s : Schemes.Point (Schemes.affine K)) (_ : Schemes.algebraMapOf s = x)
    (m : C(Pt A,Schemes.Point (Schemes.fiber (projection (R := R) K) s)))
    (_ : ∀ y, Schemes.along (Schemes.inclusion (projection K) s) (m y) = Schemes.specMap (y.comp g))
    (b : Schemes.betti (projection K) (Schemes.cut (⊤ : Ideal R)) s k),
    Represents _ k (mapping m k z) b →
    U.period (projection K) (actual U K S) (identify U K k (ofForm ω hω)) s b =
      moment F ((lift x g eq).pull k ω) z
  tame : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (F : Emb A) {k : ℕ} (v : H (∅ : Set (Pt A)) k),
    ∃ z, z ∈ supports (tame (AlgebraicBundleSheet.frame F).map k) ∧ Cycle z ∧ Represents ∅ k z v

theorem verified : Claims where
  diagram := integrates
  fiber := actual_period
  tame := tame_rep

end SharpPeriods.GeometricEvaluation
