module

public import PeriodRelativeBettiExact.Geometry
public import PeriodRelativeBettiLocalSystem.Scheme

@[expose] public section

/-!
# Operations on neighborhood cohomology induce maps on actual rational higher direct images
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite HomologicalComplex
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

structure Position (S : Schemes.Space) extends Node S where
  k : ℕ

variable {S : Schemes.Space} [LocallyOfFiniteType S.hom]

def Triple.position (A : Triple S) (j : Degree) : Position S := ⟨A.node j.tag,j.k⟩

abbrev ShQ (S : Schemes.Space) := CategoryTheory.Sheaf (Rational.J (Image.space S)) Rational.ModQ

namespace Position

variable (P : Position S)

abbrev fiber (x : Schemes.Point S) := cohom ℚ (P.space.pair x) P.k
abbrev pre : (Opens (Image.space S))ᵒᵖ ⥤ Rational.ModQ := LocalSystem.localCohomology P.k P.space
abbrev higher : ShQ S := Rational.higher P.p P.i P.k
abbrev near : ShQ S := LocalSystem.neighborhoodSheaf P.space P.k

def restrict {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U) : P.pre.obj (op U) ⟶ P.fiber x :=
  homologyMap ((cochainFunctor ℚ).map (P.space.insert hx).op) P.k

def model : P.higher ≅ P.near :=
  Rational.schemeCohomology P.p P.i P.k ≪≫
  (homologyFunctor (ShQ S) _ P.k).mapIso (LocalSystem.tubeSheaves P.p P.i).symm ≪≫ LocalSystem.neighborhood P.space P.k

def unit : P.pre ⟶ P.higher.obj :=
  toSheafify (Family.J (Schemes.Point S)) P.pre ≫ P.model.inv.hom

end Position

structure Operation (P Q : Position S) where
  map : P.pre ⟶ Q.pre
  fiber : ∀ x, P.fiber x ⟶ Q.fiber x
  compatible : ∀ {U : Opens (Schemes.Point S)} {x} (hx : x ∈ U),
    map.app (op U) ≫ Q.restrict hx = P.restrict hx ≫ fiber x

def Triple.operation (A : Triple S) (j : Degree) : Operation (A.position j) (A.position j.next) where
  map := { app := fun U => (A.tube U.unop).arrow ℚ j
           naturality := fun _ _ f => (A.enlarge _ (leOfHom f.unop)).natural ℚ j }
  fiber x := (A.fiber x).arrow ℚ j
  compatible hx := ((A.insert _ _ hx).natural ℚ j).symm

namespace Operation
variable {P Q R : Position S} (f : Operation P Q)

def higher : P.higher ⟶ Q.higher :=
  P.model.hom ≫ (Rational.sheaf (Image.space S)).map f.map ≫ Q.model.inv

theorem commutes : P.unit ≫ f.higher.hom = f.map ≫ Q.unit := by
  unfold higher Position.unit
  let F := Rational.inc (Image.space S)
  change (_ ≫ F.map P.model.inv) ≫ F.map (_ ≫ _ ≫ _) = _ ≫ _ ≫ F.map Q.model.inv
  rw [Category.assoc,← Functor.map_comp,Iso.inv_hom_id_assoc,Functor.map_comp,← Category.assoc]
  rw [← Category.assoc f.map,toSheafify_naturality]
  rfl

def id (P : Position S) : Operation P P := ⟨𝟙 _,fun _ => 𝟙 _,fun h => (Category.id_comp (P.restrict h)).trans (Category.comp_id _).symm⟩

def comp (g : Operation Q R) : Operation P R where
  map := f.map ≫ g.map
  fiber x := f.fiber x ≫ g.fiber x
  compatible hx := by rw [NatTrans.comp_app,Category.assoc,g.compatible,← Category.assoc,f.compatible,Category.assoc]

theorem identity (P : Position S) : (id P).higher = 𝟙 _ := by
  unfold higher id
  rw [CategoryTheory.Functor.map_id,Category.id_comp,Iso.hom_inv_id]

theorem compose (g : Operation Q R) : (f.comp g).higher = f.higher ≫ g.higher := by
  unfold higher comp
  rw [Functor.map_comp]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

end Operation

end SharpPeriods.RelativeBetti.LongExact
