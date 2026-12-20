module

public import PeriodRelativeBettiRational.Opens
public import PeriodRelativeBettiRational.Kernel
public import PeriodRelativeBettiImage.Lift

@[expose] public section

/-!
# The comparison with complex coefficients after sheafification
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex

variable {X : TopCat.{0}}

abbrev incN (X : TopCat.{0}) := (inc X).mapHomologicalComplex sh

def into (K : CochainComplex (Psh X) ℕ) : K ⟶ (incN X).obj ((sheafN X).obj K) where
  f n := toSheafify (J X) (K.X n)
  comm' i j _ := (toSheafify_naturality (J X) (K.d i j)).symm

def commuteN (L : CochainComplex (Image.Psh X) ℕ) :
    (sheafN X).obj ((preResN X).obj L) ≅ (forgetN X).obj ((Image.sheafN X).obj L) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (commute X).app (L.X n))
    (fun _ _ _ => ((commute X).hom.naturality _).symm)

theorem unit_comm (L : CochainComplex (Image.Psh X) ℕ) :
    into ((preResN X).obj L) ≫ (incN X).map (commuteN L).hom = (preResN X).map (Image.into L) := by
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  exact sheafComposeNatTrans_fac (J X) res (sheafificationAdjunction (J X) ModC)
    (sheafificationAdjunction (J X) ModQ) (L.X n)

variable (Z : Set X)

def incl : resolved Z ⟶ (forgetN X).obj (Image.resolved Z) :=
  (sheafN X).map (inclusion Z) ≫ (commuteN (Image.pre Z)).hom

def proj : (forgetN X).obj (Image.resolved Z) ⟶ resolved Z :=
  (commuteN (Image.pre Z)).inv ≫ (sheafN X).map (projection Z)

theorem incl_proj : incl Z ≫ proj Z = 𝟙 _ := by
  unfold incl proj
  erw [Category.assoc,Iso.hom_inv_id_assoc,← Functor.map_comp,retract,CategoryTheory.Functor.map_id]

theorem into_natural {K L : CochainComplex (Psh X) ℕ} (f : K ⟶ L) :
    f ≫ into L = into K ≫ (incN X).map ((sheafN X).map f) :=
  HomologicalComplex.Hom.ext (funext fun n => toSheafify_naturality (J X) (f.f n))

theorem incl_comm :
    into (pre Z) ≫ (incN X).map (incl Z) = inclusion Z ≫ (preResN X).map (Image.into (Image.pre Z)) := by
  unfold incl
  erw [Functor.map_comp,← Category.assoc,← into_natural,Category.assoc,unit_comm]
  rfl

theorem proj_comm :
    (preResN X).map (Image.into (Image.pre Z)) ≫ (incN X).map (proj Z) = projection Z ≫ into (pre Z) := by
  unfold proj
  erw [← unit_comm,Category.assoc,← Functor.map_comp,Iso.hom_inv_id_assoc,← into_natural]

end SharpPeriods.RelativeBetti.Rational
