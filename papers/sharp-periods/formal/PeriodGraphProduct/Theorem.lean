module

public import PeriodGraphProduct.Fiber

@[expose] public section

/-!
# Stable pairs from a product with labelled relative points
-/

noncomputable section

namespace SharpPeriods.GraphProduct

open Set Function Filter CategoryTheory Topology
open RelativeBetti
open Strata (Pull)
open Geometric (locus pos)
open Descent (level insertion)
open scoped Classical Topology
set_option autoImplicit false
variable {S X B Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {n : ℕ}


open AlgebraicGeometry
open Schemes (Space along Point)
open GeometricPeriods (Pair)
open scoped Schemes
variable {T A Z : Space} [Smooth T.hom] (p : A ⟶ T) (i : Z ⟶ A)
  (D : Product (Y:=Y) (along p) (range (along i)) n)

structure Claims : Prop where
  insert : ∀ {S X B Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
    [T2Space Y] [ContractibleSpace B] {n : ℕ} {u : X → S} {A : Set X},Product (Y:=Y) u A n →
    ∀ (g : C(B,S)) (b : B) (k : ℕ),IsIso ((integral k).map (insertion u g b A))
  scheme : ∀ {T A Z : Space} [Smooth T.hom] (p : A ⟶ T) (i : Z ⟶ A)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ} (D : Product (Y:=Y) (along p) (range (along i)) n),
    Local.Invariant (family p i) ∧ ∀ x k,IsIso ((integral k).map ((marking p i D).fiber x))

theorem verified : Claims := ⟨fun D g b => D.equivalence g b,fun p i _ _ _ _ D =>
    ⟨invariant p i D,isomorphism p i D⟩⟩

end SharpPeriods.GraphProduct
