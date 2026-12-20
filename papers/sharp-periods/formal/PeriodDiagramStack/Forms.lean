module

public import PeriodDiagramStack.Augment

@[expose] public section

/-!
# Pulling algebraic relative forms to the bottom row of the stack
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramStack

open Schemes
open scoped Schemes
variable {G : Diagram.Shape}
open AlgebraicBundleDiagram DiagramCover Hyperdescent Hyperdescent.Stack
variable {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)]
variable {N : ℕ} (M : Resolution S N)

namespace Layout
variable {S M} (A : Layout S M)

open AlgebraicBundleRelative
variable (v : S.rel.E) (j : (shape G N).Node)

def lift : S.rel.E →ₗ[ℂ] A.rings.rel.E := LinearMap.pi fun j =>
  if index j = 0 then (morph (A.origin j)).f.comp (LinearMap.proj (base j)) else 0

theorem lift_apply : A.lift v j =
    if index j = 0 then (morph (A.origin j)).f (v (base j)) else 0 := by
  unfold lift
  rw [LinearMap.pi_apply]
  split <;> rfl

theorem same_sign (h : index j = 0) : (shape G N).sign j = G.sign (base j) := by
  change (-1 : ℂ)^(G.level (base j) + index j) = _
  rw [h,Nat.add_zero]
  rfl

theorem vertical : A.rings.block.d (A.lift v) j = A.lift (S.block.d v) j := by
  rw [Block.vert,lift_apply,lift_apply]
  by_cases h : index j = 0
  · rw [ite_eq_left h,ite_eq_left h,Block.vert,map_smul,same_sign j h]
    exact congrArg (_ • ·) ((morph (A.origin j)).chain _)
  rw [ite_eq_right h,ite_eq_right h,map_zero,smul_zero]

def entry (i : G.Node) (u : S.R i →ₐ[K] A.R j) := (morph u).f (v i)

theorem stack_entry (t : (shape G N).Node) (e : (shape G N).Edge t j) :
    (shape G N).weight t j e • (A.rings.block.map t j e).f (A.lift v t) =
      if index t = 0 then (shape G N).weight t j e • A.entry v j (base t) ((A.edge t j e).comp (A.origin t)) else 0 := by
  rw [lift_apply]
  split
  · exact congrArg (_ • ·) (funext fun n => (DeRham.pull_comp (A.origin t) n (A.edge t j e) _).symm)
  rw [map_zero]
  change (shape G N).weight t j e • (0 : AlgebraicBundleRelative.Forms K (A.R j)) = 0
  exact @smul_zero ℂ (AlgebraicBundleRelative.Forms K (A.R j)) _ _ ((shape G N).weight t j e)

end Layout

end SharpPeriods.DiagramStack
