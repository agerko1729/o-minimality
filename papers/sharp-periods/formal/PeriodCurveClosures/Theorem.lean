module

public import PeriodCurveClosures.Paths

@[expose] public section

/-!
# Closed curve supports for complex points traced by a tame path
-/

noncomputable section

namespace SharpPeriods.CurveClosures

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false

open AlgebraicBundleSheet (Emb Pt frame)
open Cycles.Chains (Simp tame)
open scoped AffineRings

def Claims := ∀{X:Space} [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (j:affine A⟶X)
    (E:Emb A) {σ:Simp (Pt A) 1},σ∈tame (frame E).map 1 →
    ∃Z:Closeds X.left,Small (source Z) ∧ ∀t,along j (specMap (σ t))∈range (along (inclusion Z))

theorem verified : Claims := by
  intro X _ _ A _ _ _ j E σ h
  obtain ⟨Z,b,t⟩ := path j E h
  refine ⟨Z,small Z b,?_⟩
  rw [DeligneClosedSupports.points]
  exact t


end SharpPeriods.CurveClosures
