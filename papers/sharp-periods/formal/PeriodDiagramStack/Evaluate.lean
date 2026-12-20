module

public import PeriodDiagramStack.Origin

@[expose] public section

/-!
# Evaluating an augmented scheme arrow as an algebra homomorphism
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
variable {V : Type} [AddCommGroup V] (j : (shape G N).Node) (P : ∀ i, (S.R i →ₐ[K] A.R j) → V)

def probe (i : G.Node) (u : (ladder S M).term j ⟶ scheme S i) : V :=
  if h : u ≫ DiagramCover.param S i = parameter S M j then P i (A.fromScheme u h) else 0

theorem probe_spec (i : G.Node) (u : (ladder S M).term j ⟶ scheme S i)
    (h : u ≫ DiagramCover.param S i = parameter S M j)
    (v : S.R i →ₐ[K] A.R j) (e : specMap (v.restrictScalars ℂ) = (A.iso j).hom ≫ u) :
    A.probe j P i u = P i v := by
  rw [probe,dite_eq_left h]
  apply congrArg (P i)
  exact AlgHom.ext fun x => DFunLike.congr_fun (spec_inj ((A.from_spec u h).trans e.symm)) x

theorem probe_stack (t : (shape G N).Node) (e : (shape G N).Edge t j) :
    A.probe j P (base t) ((ladder S M).arrow t j e ≫ project S M t) =
      P (base t) ((A.edge t j e).comp (A.origin t)) := by
  apply A.probe_spec
  · rw [Category.assoc]
    exact arrow_parameter S M t j e
  change specMap ((A.pull _).comp ((A.origin t).restrictScalars ℂ)) = _
  rw [spec_comp,A.pull_spec,A.origin_spec,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]

theorem probe_base (i : G.Node) (e : G.Edge i (base j)) :
    A.probe j P i (project S M j ≫ arrow S i (base j) e) = P i ((A.origin j).comp (S.map i (base j) e)) := by
  apply A.probe_spec
  · rw [Category.assoc,arrow_param]
  change specMap (((A.origin j).restrictScalars ℂ).comp (S.abs.map i (base j) e)) = _
  rw [spec_comp,A.origin_spec,Category.assoc]
  rfl

end Layout

end SharpPeriods.DiagramStack
