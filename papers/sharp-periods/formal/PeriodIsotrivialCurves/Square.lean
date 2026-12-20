module

public import PeriodIsotrivialCurves.Universal

@[expose] public section

/-!
# Trivializations at arbitrary cartesian base changes
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}

open ProjectiveMotion (ambient base target total)
variable {p : L ⟶ S} {Y U : Space}
variable (p) (g : T ⟶ S)
structure Square where
  A : Space
  j : A ⟶ L
  r : A ⟶ T
  pb : IsPullback j.left r.left p.left g.left

abbrev square : Square p g := ⟨_,pr₁ p g,pr₂ p g,IsPullback.of_hasPullback p.left g.left⟩

namespace Square
variable {p g} (D : Square p g)
theorem comm : D.j ≫ p=D.r ≫ g := Over.OverMorphism.ext D.pb.w
theorem ext {a b : Y ⟶ D.A} (e : a ≫ D.j=b ≫ D.j) (h : a ≫ D.r=b ≫ D.r) : a=b :=
  Over.OverMorphism.ext (D.pb.hom_ext (congrArg Over.Hom.left e) (congrArg Over.Hom.left h))

variable (a : Y ⟶ L) (b : Y ⟶ T) (c : a ≫ p=b ≫ g)
def lift : Y ⟶ D.A := Over.homMk (D.pb.lift _ _ (congrArg Over.Hom.left c)) (by
  rw [←D.r.w,←Category.assoc,IsPullback.lift_snd,b.w])
theorem left : D.lift a b c ≫ D.j=a := Over.OverMorphism.ext (D.pb.lift_fst _ _ _)
theorem right : D.lift a b c ≫ D.r=b := Over.OverMorphism.ext (D.pb.lift_snd _ _ _)

abbrev paste {h : U ⟶ T} (E : Square D.r h) : Square p (h ≫ g) :=
  ⟨E.A,E.j ≫ D.j,E.r,E.pb.paste_horiz D.pb⟩
end Square


end SharpPeriods.IsotrivialCurves
