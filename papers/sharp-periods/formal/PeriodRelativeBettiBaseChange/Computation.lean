module

public import PeriodRelativeBettiBaseChange.Stalk
public import PeriodRelativeBettiBaseChange.Higher

@[expose] public section

/-!
# The pullback comparison on actual stalks agrees with restriction to the geometric fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact Schemes
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Position S) (u : T ⟶ S) (x : Point T)

abbrev site (x : Point S) := Transfer.atPoint (X := Image.space S) x

theorem in_repr (y : Point S) : (unit A y).hom =
    (Transfer.ph (T := Image.space S) y (pre A)).hom ≫ (site y).map A.model.inv :=
  (st y).map_comp _ _

namespace Transfer
variable {X Y : TopCat.{0}} (f : X ⟶ Y) (y : X) {P : Rational.Psh Y} {Q : Rational.Psh X}
    {F : Rational.Sh Y} {G : Rational.Sh X} (a : F ≅ (Rational.sheaf Y).obj P) (b : G ≅ (Rational.sheaf X).obj Q)
    (t : P ⟶ (out f).obj Q)

theorem transport :
    ((ph (f y) P).hom ≫ (atPoint (f y)).map a.inv) ≫ (source f y F).hom ≫
        (atPoint y).map ((back f).map a.hom ≫ change f t ≫ b.inv) =
      germ f t y ≫ (ph y Q).hom ≫ (atPoint y).map b.inv := by
  erw [(atPoint y).map_comp,(atPoint y).map_comp (change f t),Category.assoc,← Category.assoc (source f y F).hom,
    ← source_natural,Category.assoc,← (atPoint (f y)).map_comp_assoc,Iso.inv_hom_id,CategoryTheory.Functor.map_id,
    Category.id_comp,← Category.assoc (source f y _).hom,← Category.assoc,compute,Category.assoc]
end Transfer

theorem onStalk : (Transfer.source (Image.map u) x A.higher).hom ≫ (site x).map (higher A u) =
    atFiber A u x := by
  unfold atFiber
  apply (Iso.eq_inv_comp _).mpr
  rw [in_repr,in_repr]
  exact Transfer.transport (Image.map u) x A.model (target A u).model (classify A u)

theorem specialization :
    (Transfer.source (Image.map u) x A.higher).hom ≫ (site x).map (higher A u) ≫ spec (target A u) x =
      spec A (along u x) ≫ (groups A u x).hom := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spec (target A u) x) (onStalk A u x)).trans (commutes A u x))

theorem compatible_stalk {B : Position S} (v : Operation A B) (y : Point S) :
    (site y).map v.higher ≫ spec B y = spec A y ≫ v.fiber y := by
  apply (cancel_epi (unit A y).hom).mp
  have he : (unit A y).hom ≫ (site y).map v.higher = (st y).map v.map ≫ (unit B y).hom :=
    ((st y).map_comp _ _).symm.trans (((st y).congr_map v.commutes).trans ((st y).map_comp _ _))
  erw [← Category.assoc,he,Category.assoc,spec,Iso.hom_inv_id_assoc,spec,Category.assoc,Iso.hom_inv_id_assoc,compatible]

end SharpPeriods.RelativeBetti.BaseChange
