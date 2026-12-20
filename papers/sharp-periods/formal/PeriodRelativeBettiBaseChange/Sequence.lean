module

public import PeriodRelativeBettiBaseChange.Connecting
public import PeriodRelativeBettiBaseChange.Realization

@[expose] public section

/-!
# The shifted long exact sequence of the original rational sheaves on the regular modules
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

namespace OriginalLES

variable {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
    (u : T ⟶ S) (A : Triple S)

abbrev ComputesAll := ∀ i, Computes (A.node i) u

theorem all_proper [IsProper A.p.left] : ComputesAll u A := by
  intro i
  let _ := proper_node A i
  exact proper_computes _ _

variable (h : ComputesAll u A) (l : (A.change u).Stable) (d : ℤ) (j : Degree)

def preIso : (pullQ u).obj (A.position j).higher ≅ ((A.change u).position j).higher :=
  @asIso _ _ _ _ (onPair u A j) (base_iso _ _ _ (h j.tag))

def linked : originalQ (A.node j.tag) u ≅ (image ((A.change u).node j.tag)).obj :=
  baseQ _ _ (h j.tag) ≪≫ eqToIso (congrArg (fun B : Node T => (image B).obj) (A.change_node u j.tag).symm)

abbrev finiteRange :=
  Perverse.rangeQ _ _ (l j.tag) (PerversePeriods.boundedBy ((A.change u).object l j))

abbrev term := (PerverseLift.carry (linked u A h j) (finiteRange u A l j)).image d (j.k+d)

def identify : term u A h l d j ≅ PerversePeriods.layer ((A.change u).object l j) d :=
  PerverseLift.lift (linked u A h j) (finiteRange u A l j) d (j.k+d)

abbrev place := Perverse.place ℚ (Image.space T) d

def shown : term u A h l d j ≅ (place (T := T) d).obj ((pullQ u).obj (A.position j).higher) :=
  identify u A h l d j ≪≫ PerverseMorphisms.atQ _ _ ≪≫ (place d).mapIso (preIso u A h j).symm

def step : term u A h l d j ⟶ term u A h l d j.next :=
  PerverseMorphisms.Change.send (place d) (shown u A h l d j) (shown u A h l d j.next) ((pullQ u).map (A.arrow j))

private theorem mate {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b s t : C} {p q r x : D} (i : p ≅ q) (w : r ≅ x) (y : q ≅ F.obj s) (z : x ≅ F.obj t)
    (f : a ≅ s) (g : b ≅ t) (u : a ⟶ b) (v : s ⟶ t) (h : f.hom ≫ v = u ≫ g.hom) :
    PerverseMorphisms.Change.send F (i ≪≫ y ≪≫ F.mapIso f.symm) (w ≪≫ z ≪≫ F.mapIso g.symm) u ≫ w.hom =
      i.hom ≫ PerverseMorphisms.Change.send F y z v := by
  change ((i.hom ≫ y.hom ≫ F.map f.inv) ≫ F.map u ≫ (F.map g.hom ≫ z.inv) ≫ w.inv) ≫ w.hom =
    i.hom ≫ y.hom ≫ F.map v ≫ z.inv
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,← F.map_comp_assoc,← h,Iso.inv_hom_id_assoc]

theorem shift_step : step u A h l d j ≫ (identify u A h l d j.next).hom =
    (identify u A h l d j).hom ≫ ((A.change u).operation j).perverse :=
  mate (place d) _ _ _ _ _ _ _ _ (compatible u A j)

end OriginalLES

end SharpPeriods.RelativeBetti.BaseChange
