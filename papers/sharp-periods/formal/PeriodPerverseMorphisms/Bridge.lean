module

public import PeriodPerverseMorphisms.Layers

@[expose] public section

/-!
# Naturality on the given perverse comparisons, including the cohomological shift
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open RelativeBetti.Perverse RelativeBetti.Coefficients
open PerversePeriods GeometricPeriods
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] (P Q : Pair S) (d : ℤ)
local notation "T" => RelativeBetti.Image.space S

abbrev std := HodgeSheaf.derivedSheaf (X := S) 0 ⋙ shiftFunctor _ d

def adjust : place ℂ T d ≅ std (S := S) d :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ _ 0) _

private theorem reduce {C : Type*} [Category C] {X Y Z U V W : C}
    (a : X ≅ Y) (b : Y ≅ Z) (c : Z ≅ U) (f : V ≅ U) (e : U ≅ W) :
    (a ≪≫ b ≪≫ c ≪≫ f.symm) ≪≫ f ≪≫ e = (a ≪≫ b ≪≫ c) ≪≫ e := by
  apply Iso.ext
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]

theorem adjusted : bridge P d = atC P d ≪≫ (adjust d).app P.cohom :=
  reduce _ _ _ _ _

theorem asShift (g : P.cohom ⟶ Q.cohom) :
    cMap P Q d g = Change.send (std d) (bridge P d) (bridge Q d) g := by
  rw [adjusted,adjusted]
  exact Change.natural _ (adjust d) _ _ g

variable {P Q d} (A : Realization P d) (B : Realization Q d) (f : arrow A B)

def betti : P.cohom ⟶ Q.cohom := cohomology A.image.comparison B.image.comparison f

private theorem compatible {C : Type*} [Category C] {X Y U V R Z : C}
    (i : X ≅ U) (j : Y ≅ V) (a : U ≅ R) (b : V ≅ Z) (p : U ⟶ V) (q : R ⟶ Z)
    (h : p ≫ b.hom = a.hom ≫ q) :
    (i ≪≫ a).hom ≫ q ≫ (j ≪≫ b).inv = i.hom ≫ p ≫ j.inv := by
  simp only [Iso.trans_hom,Iso.trans_inv,Category.assoc,← reassoc_of% h,Iso.hom_inv_id_assoc]

theorem corresponds : focus A B f = cMap P Q d (betti A B f) := by
  rw [asShift,focus,← A.recovers,← B.recovers]
  exact compatible _ _ _ _ _ _ (shifted A.image.comparison B.image.comparison f)

theorem betti_bijective : Bijective (betti A B) := by
  refine ⟨fun q r h => (bijective A B).1 (by rw [corresponds,corresponds,h]),fun g => ?_⟩
  obtain ⟨a,ha⟩ := (bijective A B).2 (cMap P Q d g)
  exact ⟨a,(c_bijective P Q d).1 ((corresponds A B a).symm.trans ha)⟩

end SharpPeriods.PerverseMorphisms
