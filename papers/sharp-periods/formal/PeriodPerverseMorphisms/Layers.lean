module

public import PeriodPerverseMorphisms.Change

@[expose] public section

/-!
# Changing coefficients on morphisms of the actual rational perverse layer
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

abbrev extend := RelativeBetti.Rational.complexify T
abbrev coef := RelativeBetti.Rational.compareHigher P.p P.i P.degree

def atQ : layer P d ≅ (place ℚ T d).obj (higher P) :=
  (rangeQ P.p P.i P.stable (boundedBy P)).degree d P.degree

def atC : source P d ≅ (place ℂ T d).obj P.cohom :=
  (derivedExtension T).mapIso (atQ P d) ≪≫ (placeExtension d T).app (higher P) ≪≫
    (place ℂ T d).mapIso (coef P)

abbrev qMap := Change.send (place ℚ T d) (atQ P d) (atQ Q d)
abbrev cMap := Change.send (place ℂ T d) (atC P d) (atC Q d)
abbrev complexify := Change.send extend (coef P).symm (coef Q).symm

theorem q_bijective : Bijective (qMap P Q d) := Change.bijective _ _ _
theorem c_bijective : Bijective (cMap P Q d) := Change.bijective _ _ _

namespace Change
variable {C D E K : Type*} [Category C] [Category D] [Category E] [Category K]
  (F : C ⥤ D) (G : D ⥤ E) (R : C ⥤ K) (L : K ⥤ E) (θ : F ⋙ G ≅ R ⋙ L)
  {A B : C} {X Y : D} {U V : K}

theorem scalars (a : X ≅ F.obj A) (b : Y ≅ F.obj B) (c : R.obj A ≅ U) (e : R.obj B ≅ V) (k : A ⟶ B) :
    G.map (send F a b k) =
      send L (G.mapIso a ≪≫ θ.app A ≪≫ L.mapIso c) (G.mapIso b ≪≫ θ.app B ≪≫ L.mapIso e)
        (send R c.symm e.symm k) := by
  rw [send_map,natural _ θ,successive]
  change _ = send (R ⋙ L)
    ((G.mapIso a ≪≫ θ.app A ≪≫ L.mapIso c) ≪≫ (L.mapIso c).symm)
    ((G.mapIso b ≪≫ θ.app B ≪≫ L.mapIso e) ≪≫ (L.mapIso e).symm) k
  simp only [Iso.trans_assoc,Iso.self_symm_id,Iso.trans_refl]
end Change

theorem extension (f : higher P ⟶ higher Q) :
    (derivedExtension T).map (qMap P Q d f) = cMap P Q d (complexify P Q f) :=
  Change.scalars _ _ _ _ (placeExtension d T) (atQ P d) (atQ Q d) (coef P) (coef Q) f

end SharpPeriods.PerverseMorphisms
