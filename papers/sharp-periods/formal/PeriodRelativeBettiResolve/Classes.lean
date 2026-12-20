module

public import PeriodRelativeBettiResolve.Frame

@[expose] public section

/-!
# Actual relative Betti groups in each scheme fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry Schemes Hypercover
open scoped Schemes

variable {N : ℕ} {X Y S : Space} {i : Y ⟶ X} (C : Hypercover.Pair i N N)
  (p : X ⟶ S)

abbrev bundle : Diagram.Bundle (shape N) (Point S) where
  X := (full C.map).X
  locus j s := Base.locus (Base.parameter C p j) s
  map j l e _ := ⟨fun x => ⟨along ((ladder C.map).arrow j l e) x.1,(Category.assoc _ _ _).trans
    ((congrArg (x.1 ≫ ·) (Base.arrow_parameter C p j l e)).trans x.2)⟩,
    ((continuous_along _).comp continuous_subtype_val).subtype_mk _⟩

def canonical : Frame C p id (bundle C p) where
  chart _ := id
  embedding _ := IsEmbedding.id
  locus _ _ _ := Iff.rfl
  covers _ _ := fun x _ => ⟨x,rfl⟩
  law _ _ _ _ _ := rfl

namespace Frame

variable {C p} {W : Type} {a : W → Point S} {L : Diagram.Bundle (shape N) W}
  (F : Frame C p a L) (t : W) {k : ℕ}
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  [LocallyOfFiniteType S.hom] [CompactSpace S.left]

theorem resolves (hk : k+2 ≤ N) : Resolves (L.fiber t) (Base.part (i := i) p (a t)) (F.targets t) k :=
  (F.model t).move (F.target t) (Base.fiber C p (a t) hk)

variable [IsClosedImmersion (a t).left] (hk : k+2 ≤ N)

/-- This comparison lands in Mathlib relative singular homology on
the scheme-theoretic fiber, with its usual topological realization. -/
def classes : (L.fiber t).H k ≃ betti p i (a t) k :=
  (F.resolves t hk).classes.trans (Schemes.identify p i (a t) k).symm

def linear : (L.fiber t).Betti k ≃ₗ[ℂ] betti p i (a t) k :=
  (F.resolves t hk).linear.trans (((Cycles.Transport.singular k).mapIso (pointIso p i (a t))).symm.toLinearEquiv)

theorem linear_apply (z : (L.fiber t).H k) : F.linear t hk ((L.fiber t).identify k z) = F.classes t hk z := by
  exact congrArg (Schemes.identify p i (a t) k).symm ((F.resolves t hk).linear_apply z)

theorem identified (z : (L.fiber t).H k) :
    Schemes.identify p i (a t) k (F.classes t hk z) = (F.resolves t hk).classes z :=
  (Schemes.identify p i (a t) k).apply_symm_apply _

end Frame

end SharpPeriods.Hyperdescent.Pair
