module

public import PeriodRelativeBettiStack.Model
public import PeriodRelativeBettiStack.Push
public import PeriodDiagramStack.Augment

@[expose] public section

/-!
# Augmentation of the diagrams over an arbitrary parameter space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.DiagramStack

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes AlgebraicBundleDiagram AlgebraicBundleSheet
open Hyperdescent Hyperdescent.Stack
open scoped Schemes AffineRings
variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] {S : Rings K G}
  [∀ i, Algebra.FiniteType ℂ (S.R i)] {N : ℕ} {M : DiagramCover.Resolution S N} (A : Layout S M)
namespace Layout

variable {V : Type} [TopologicalSpace V] (f : V → Pt K)
  (i : G.Node) (j : (shape G N).Node) (u : S.R i →ₐ[K] A.R j)

theorem over_project (y : Pt (A.R j)) :
    S.projection i (pre (u.restrictScalars ℂ) y) = A.rings.projection j y :=
  AlgHom.ext fun b => congrArg y (u.commutes b)

def overRing : C(A.rings.bundle.space f j,S.bundle.space f i) where
  toFun y := ⟨(y.val.1,pre (u.restrictScalars ℂ) y.val.2),(A.over_project i j u y.val.2).trans y.prop⟩
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    ((pre (u.restrictScalars ℂ)).continuous.comp continuous_subtype_val.snd)).subtype_mk _

def targets (t : (shape G N).Node) := A.overRing f (base t) t (A.origin t)

theorem stack_link (t : (shape G N).Node) (e : (shape G N).Edge t j) :
    (A.targets f t).comp ((A.rings.bundle.pull f (A.rings.joint f)).map t j e) =
      A.overRing f (base t) j ((A.edge t j e).comp (A.origin t)) := by
  ext y : 1
  exact Subtype.ext (Prod.ext rfl (AlgHom.ext fun _ => rfl))

theorem base_link (e : G.Edge i (base j)) :
    ((S.bundle.pull f (S.joint f)).map i (base j) e).comp (A.targets f j) =
      A.overRing f i j ((A.origin j).comp (S.map i (base j) e)) := by
  ext y : 1
  exact Subtype.ext (Prod.ext rfl (AlgHom.ext fun _ => rfl))

theorem aligned : Aligned (S.bundle.pull f (S.joint f)) (A.rings.bundle.pull f (A.rings.joint f)) (A.targets f) := by
  intro j X _ _ F
  have e := A.augmented j (fun i u => F i (A.overRing f i j u))
  simp only [← A.stack_link,← A.base_link] at e
  exact e

variable [Algebra.FiniteType ℂ K] {k : ℕ} (hk : k+2 ≤ N) (v : V) {x : Pt K} (hv : f v = x)

theorem square (b : (A.rings.bundle.fiber x).Betti k) :
    (A.aligned f).lin k ((A.rings.bundle.includeAt f (A.rings.joint f) v hv).betti k b) =
      (S.bundle.includeAt f (S.joint f) v hv).betti k (A.linear hk x b) :=
  (A.aligned f).natural (A.computes hk x) _ _ (fun _ _ => rfl) b

end Layout

end SharpPeriods.DiagramStack
