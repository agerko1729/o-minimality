module

public import PeriodGeometricSingle.Value
public import PeriodGeometricDiagram.Change
public import PeriodRelativeBettiSingle.Travel

@[expose] public section

/-!
# Homology over an algebraic chart agrees with the original affine family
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
  [AlgebraicGeometry.LocallyOfFiniteType (Schemes.affine K).hom] (k : ℕ)
open GeometricDiagram

def source : Link (rings K R) k (proj K R) (mark R) (spec K) univ where
  homology u := linear K R k u
  travels {u v} γ _ b c := by
    obtain ⟨x,rfl⟩ := ((system K R u).identify k).surjective b
    obtain ⟨y,rfl⟩ := ((system K R v).identify k).surjective c
    unfold Travel
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    have ht := Hyperdescent.Single.travels K R k γ x y
    rw [← linear_apply K R k u x,← linear_apply K R k v y] at ht
    exact ht

open CategoryTheory AlgebraicGeometry
variable {L : Type} [CommRing L] [Algebra ℂ L] {p : K →ₐ[ℂ] L} {B : Rings L shape}
  (v : AlgebraicBundleBase.Morphism p (rings K R) B) (h : v.Cartesian)
  (f : Schemes.affine L ⟶ Schemes.affine K) (hf : Schemes.specMap p = f)

def link : Link B k (proj K R) (mark R) (points f) univ :=
  ((source k).pull h (mapsTo_univ _ _)).relabel _ fun u => by
    change Schemes.specMap (u.comp p) = Schemes.specMap u ≫ f
    rw [Schemes.spec_comp,hf]

theorem evaluation {W : Type*}
    (a : ∀ s, Schemes.betti (proj K R) (mark R) s k → W)
    (u : Pt L) (c : cycles B k u) :
    a _ ((link k v h f hf).homology u c) = a _ (linear K R k _ ((v.fiber u).betti k c)) :=
  GeometricDiagram.moved a ((Schemes.spec_comp u p).trans (congrArg (Schemes.specMap u ≫ ·) hf))
    (linear K R k (u.comp p) ((v.fiber u).betti k c))

end SharpPeriods.GeometricSingle
