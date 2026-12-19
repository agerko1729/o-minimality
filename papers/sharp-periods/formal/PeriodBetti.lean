module

public import PeriodBetti.Scalar

@[expose] public section

/-! # Period transport along arbitrary paths of closed scheme pairs -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths


open Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))
    {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → Horizontal.Vector r)


/-- The lifted class and horizontal vector are uniquely determined
on either side, and agree on every cohomology class throughout. -/
theorem verified (h : Regular p f γ) (a : betti p f u k) :
    (∃! b, Schemes.Travels p f k γ a b) ∧
    (∃! J, Along A p e γ J ∧ J 0 = vector A p E e u a) ∧
    (∀ J, Along A p e γ J → J 0 = vector A p E e u a →
      ∀ (i : unitInterval) (s : Concrete.base K) (hs : γ i = s) (z : A.Cohomology p k),
        functional A p e s (J i) z = A.period p E z s (lift p f k γ (products p f γ h) i hs a)) ∧
    (Bijective (comparison A p E e u) ↔ Bijective (comparison A p E e v)) :=
  ⟨travels p f k γ (products p f γ h) a, continuation A p E e γ h a,
    fun J hJ hj i _ hs z => every_class A p E e γ J h a hJ hj i hs z, perfect_iff A p E e γ h⟩


end SharpPeriods.Variation.Paths
