module

public import PeriodIntrinsicFibers
public import PeriodOrderedMarks

@[expose] public section

/-!
# The stratum comparison with a scheme fiber preserves canonical marked structures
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

open Schemes (actual fiberMap pointIso geometric)
open IntrinsicFibers (Canonical Coh)
open DeligneStrata (Structure induced)
variable (p : L ⟶ S) (i : Z ⟶ L) (k : ℕ) (g : T ⟶ S) (x : Point T)
  [IsClosedImmersion x.left] [IsClosedImmersion (along g x).left]

def move {z : Point S} (e : along g x=z) : actual (pr₂ p g) (pullMap p g i) x ≅ actual p i z :=
  ((pointIso (pr₂ p g) (pullMap p g i) x ≪≫ (geometric p i g).iso x) ≪≫
     (pointIso p i (along g x)).symm) ≪≫ eqToIso (congrArg (actual p i) e)

abbrev marksAt (y : Point S) := range (along (fiberMap p y i))
theorem back {z : Point S} (e : along g x=z)
    {M : Coh (X:=fiber p z) (marksAt p i z) k}
    {N : Coh (X:=fiber (pr₂ p g) x) (marksAt (pr₂ p g) (pullMap p g i) x) k}
    (m : Canonical M) (s : M.Maps N (induced (move p i g x e) k).dualMap.toLinearMap) : Canonical N := by
  subst z
  have t : move p i g x rfl=Schemes.Canonical.comparison p i g x := by
    apply Iso.ext
    change (((pointIso _ _ _).hom ≫ ((geometric p i g).iso x).hom) ≫ (pointIso p i (along g x)).inv) ≫ 𝟙 _=_
    rw [Category.comp_id,←Schemes.Canonical.comm,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [t] at s
  exact IntrinsicFibers.rebase (Schemes.Canonical.iso p g x) (Schemes.Canonical.relative p i g x) m s


end SharpPeriods.IsotrivialCurves
