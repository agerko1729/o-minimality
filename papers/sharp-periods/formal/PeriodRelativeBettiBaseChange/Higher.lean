module

public import PeriodRelativeBettiBaseChange.Open
public import PeriodRelativeBettiBaseChange.Inverse

@[expose] public section

/-!
# Pullback morphism between the actual rational higher direct images
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact Schemes Set Topology
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Position S) (u : T ⟶ S)

abbrev inverseImage := Transfer.back (Image.map u)

def higher : (inverseImage u).obj A.higher ⟶ (target A u).higher :=
  (inverseImage u).map A.model.hom ≫ Transfer.change (Image.map u) (classify A u) ≫ (target A u).model.inv

theorem higher_iso (h : ∀ x, IsIso (change A u x)) : IsIso (higher A u) := by
  let hh := Transfer.iso (Image.map u) (classify A u) h
  exact ((inverseImage u).mapIso A.model ≪≫ @asIso _ _ _ _ _ hh ≪≫ (target A u).model.symm).isIso_hom

theorem good (h : ∀ x, Good A (along u x)) (ht : ∀ x, Good (target A u) x) : IsIso (higher A u) :=
  higher_iso A u fun x => change_iso A u x (h x) (ht x)

theorem opened (h : IsOpenEmbedding (along u)) : IsIso (higher A u) := higher_iso A u (open_iso A u h)

theorem immersion [IsOpenImmersion u.left] : IsIso (higher A u) := opened A u (along_embedding u)

def atFiber (x : Point T) : stalk A (along u x) ⟶ stalk (target A u) x :=
  (unit A (along u x)).inv ≫ change A u x ≫ (unit (target A u) x).hom

theorem commutes (x : Point T) : atFiber A u x ≫ spec (target A u) x = spec A (along u x) ≫ (groups A u x).hom := by
  simp only [atFiber,spec,Category.assoc,Iso.hom_inv_id_assoc,compatible_fiber]

end SharpPeriods.RelativeBetti.BaseChange
