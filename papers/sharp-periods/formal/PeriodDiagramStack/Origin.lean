module

public import PeriodDiagramStack.Rings

@[expose] public section

/-!
# The augmented maps of coordinate algebras over the original base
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

variable {i : G.Node} {j : (shape G N).Node}

def fromScheme (u : (ladder S M).term j ⟶ scheme S i)
    (h : u ≫ DiagramCover.param S i = parameter S M j) : S.R i →ₐ[K] A.R j := by
  let v := algebraMapOf ((A.iso j).hom ≫ u)
  have he : v.comp (IsScalarTower.toAlgHom ℂ K (S.R i)) = A.param j := by
    apply spec_inj
    unfold v param
    rw [spec_comp,spec_recover,spec_recover,Category.assoc]
    exact congrArg ((A.iso j).hom ≫ ·) h
  exact {v.toRingHom with commutes' x := DFunLike.congr_fun he x}

theorem from_spec (u : (ladder S M).term j ⟶ scheme S i) (h) :
    specMap ((A.fromScheme u h).restrictScalars ℂ) = (A.iso j).hom ≫ u :=
  spec_recover _

variable (j)
def origin : S.R (base j) →ₐ[K] A.R j := A.fromScheme (project S M j) rfl
theorem origin_spec : specMap ((A.origin j).restrictScalars ℂ) = (A.iso j).hom ≫ project S M j :=
  A.from_spec _ _

open AlgebraicBundleSheet
open scoped AffineRings
variable (x : Pt K)

abbrev character := pre ((A.origin j).restrictScalars ℂ)
theorem projection (y : Pt (A.R j)) : S.projection (base j) (A.character j y) = A.rings.projection j y :=
  AlgHom.ext fun b => congrArg y ((A.origin j).commutes b)

def augment : C((A.rings.bundle.fiber x).X j,(S.bundle.fiber x).X (base j)) :=
  ⟨fun y => ⟨A.character j y.val,(A.projection j y.val).trans y.prop⟩,
    ((A.character j).continuous.comp continuous_subtype_val).subtype_mk _⟩

end Layout

end SharpPeriods.DiagramStack
