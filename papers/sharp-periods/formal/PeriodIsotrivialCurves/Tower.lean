module

public import PeriodIsotrivialCurves.Square

@[expose] public section

/-!
# Transport across a tower of scheme pullbacks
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
variable {f : T ⟶ S} {g : U ⟶ S}
  (D : Square p f) (F : Square p g) (h : U ⟶ T) (e : h ≫ f=g)

namespace Square
def enter : F.A ⟶ D.A := D.lift F.j (F.r ≫ h) (by rw [comm,Category.assoc,e])
theorem up : D.enter F h e ≫ D.j=F.j := D.left _ _ _
theorem back : D.enter F h e ≫ D.r=F.r ≫ h := D.right _ _ _

variable (d : Product D.r X)
abbrev old (a : Y ⟶ U) (b : Y ⟶ X) := d.lift (a ≫ h) b
def raised (a : Y ⟶ U) (b : Y ⟶ X) : Y ⟶ F.A :=
  F.lift (D.old h d a b ≫ D.j) a (by
    rw [Category.assoc,comm,←Category.assoc,old,d.fst,Category.assoc,e])

theorem agrees (a : Y ⟶ U) (b : Y ⟶ X) : D.raised F h e d a b ≫ D.enter F h e=D.old h d a b := by
  apply D.ext
  · rw [Category.assoc,up,raised,left]
  · rw [Category.assoc,back,←Category.assoc,raised,right,old,d.fst]

def model : Description F.r X where
  c := D.enter F h e ≫ d.coord
  lift := D.raised F h e d
  fst _ _ := F.right _ _ _
  snd a b := by rw [←Category.assoc,agrees,old,d.snd]
  ext {Y} {a b} s t := by
    have w : a ≫ D.enter F h e=b ≫ D.enter F h e := by
      apply d.ext
      · rw [Category.assoc,Category.assoc,back,←Category.assoc,←Category.assoc,s]
      simpa only [Category.assoc] using t
    apply F.ext _ s
    rw [←up D F h e,←Category.assoc,←Category.assoc,w]

def reindex : Product F.r X := (D.model F h e d).build
end Square


end SharpPeriods.IsotrivialCurves
