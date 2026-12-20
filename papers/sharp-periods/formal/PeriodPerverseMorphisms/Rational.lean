module

public import PeriodPerverseMorphisms.Bridge

@[expose] public section

/-!
# Rationality of a derived morphism detected on the coefficient map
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

open RelativeBetti.Rational (forget adjunction)

private theorem mate {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) {U V : C} {X Y : D} (a : F.obj U ≅ X) (b : F.obj V ≅ Y) (k : U ⟶ V) (t : X ⟶ Y) :
    Change.send F a.symm b.symm k = t ↔ h.homEquiv _ _ a.hom ≫ G.map t = k ≫ h.homEquiv _ _ b.hom := by
  change a.inv ≫ F.map k ≫ b.hom = t ↔ _
  rw [Iso.inv_comp_eq,← h.homEquiv_naturality_right,← h.homEquiv_naturality_left,
    (h.homEquiv U Y).apply_eq_iff_eq,eq_comm]

def Square (g : higher P ⟶ higher Q) (t : P.cohom ⟶ Q.cohom) :=
  into P.p P.i P.degree ≫ (forget T).map t = g ≫ into Q.p Q.i Q.degree

theorem square_iff (g : higher P ⟶ higher Q) (t : P.cohom ⟶ Q.cohom) :
    complexify P Q g = t ↔ Square P Q g t := mate (adjunction T) (coef P) (coef Q) g t

variable {P Q d} (A : Realization P d) (B : Realization Q d) (f : arrow A B)

def Compares (g : layer P d ⟶ layer Q d) :=
  A.comparison.hom ≫ (shiftFunctor _ d).map (deRham f) = (derivedExtension T).map g ≫ B.comparison.hom

theorem compares_iff (g : higher P ⟶ higher Q) :
    Compares A B f (qMap P Q d g) ↔ Square P Q g (betti A B f) := by
  unfold Compares
  rw [← square,extension,corresponds,cancel_mono]
  exact (c_bijective P Q d).1.eq_iff.trans (eq_comm.trans (square_iff _ _ _ _))

theorem comparison (g : layer P d ⟶ layer Q d) : ∃! f : arrow A B, Compares A B f g :=
  unique A B ((derivedExtension T).map g)

end SharpPeriods.PerverseMorphisms
