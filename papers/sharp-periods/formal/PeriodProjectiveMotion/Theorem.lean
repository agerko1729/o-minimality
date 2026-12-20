module

public import PeriodProjectiveMotion.Comparison

@[expose] public section

/-!
# Intrinsic filtered comparison and boundary admissibility for arbitrary moving sections
-/

noncomputable section

namespace SharpPeriods.ProjectiveMotion

open Set Function Filter CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneTerms (Pure)
open DeligneCech (points)
open PureAtlas (structureMap)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {S X A Z : Space} {n : ℕ}


open DeligneStrata (Structure)
local instance properProj [PureIntrinsic.Projective X] : IsProper X.hom := PureIntrinsic.proper X
local instance t2 [IsProper X.hom] : T2Space (Point X) := DeligneModification.hausdorff X
attribute [local instance] finite compact

variable [Smooth S.hom] [CompactSpace S.left]
    [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    (b : Fin n → (S ⟶ X)) (t : Distinct b)

def data (k : ℕ) := pair (base S X) (inclusion b) (model b t _ (union b)) k
def Comparison (i : Z ⟶ ambient S X) [IsClosedImmersion i.left] (k : Union b i) :=
  ∃ r : Pure X,@Result _ _ _ _ _ _ _ _ (base S X) i _ (model b t i k) _ r
abbrev Graphs := Comparison b t (inclusion b) (union b)

theorem given (i : Z ⟶ ambient S X) [IsClosedImmersion i.left] (k : Union b i) : Comparison b t i k :=
    standard (base S X) i (model b t i k) b (fun _ _ => rfl)

theorem graphs : Graphs b t := given b t _ _

def Claims := ∀ {S X : Space} [Smooth S.hom] [CompactSpace S.left]
    [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    {n : ℕ} (b : Fin n → (S ⟶ X)) (t : Distinct b),Graphs b t ∧
    ∀ {Z : Space} (i : Z ⟶ ambient S X) [IsClosedImmersion i.left] (k : Union b i),Comparison b t i k

theorem verified : Claims :=
  fun b t => ⟨graphs b t,fun i _ k => given b t i k⟩

end SharpPeriods.ProjectiveMotion
