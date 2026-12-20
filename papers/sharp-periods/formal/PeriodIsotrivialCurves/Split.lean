module

public import PeriodIsotrivialCurves.Order

@[expose] public section

/-!
# Intrinsic admissibility on every ordering cover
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

variable [Smooth S.hom] (P : Pair S) (d : Product P.p X)
  [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
  (B : Splitting (P.i ≫ P.p) n)
open MixedInverseImage (Stable change matching)
theorem smooth (g : T ⟶ S) [Etale g.left] : Smooth T.hom := by rw [←g.w];infer_instance
theorem finite (g : T ⟶ S) [LocallyOfFiniteType g.left] : LocallyOfFiniteType (pull P.p g).hom := by
  have : LocallyOfFiniteType (pr₁ P.p g).left := inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst P.p.left g.left))
  rw [←(pr₁ P.p g).w];infer_instance
theorem compact (g : T ⟶ S) [QuasiCompact g.left] : CompactSpace (pull P.p g).left := by
  have : QuasiCompact (pr₁ P.p g).left := inferInstanceAs (QuasiCompact (Limits.pullback.fst P.p.left g.left))
  exact QuasiCompact.compactSpace_of_compactSpace (pr₁ P.p g).left

local instance : IsProper X.hom := PureIntrinsic.proper X
local instance : T2Space (Point X) := DeligneModification.hausdorff X

include d in
theorem upstairs [Smooth B.T.hom] [LocallyOfFiniteType (pull P.p B.g).hom] [CompactSpace (pull P.p B.g).left] :
    ∃ h : Stable P B.g,Good (change P B.g h) := by
  let E := d.pull B.g
  let a := b d P.i B
  have u := distinct d P.i B
  have v := incidence d P.i B
  let F := E.graph _ a u v
  exact ⟨(GraphProduct.invariant _ _ F).stable,E.ordered _ a u v P.degree⟩

include d in
theorem constant [IsFinite (P.i ≫ P.p).left] [Etale (P.i ≫ P.p).left]
    (h : ∀ x,(OrderedMarks.Fiber (P.i ≫ P.p) x).ncard=n) : Good P := by
  let A := OrderedMarks.split (P.i ≫ P.p) n
  have := smooth A.g
  have := finite P A.g
  have := compact P A.g
  obtain ⟨t,c⟩ := upstairs P d A
  exact IntrinsicFibers.trace P A.g t (OrderedMarks.single _ h) (fun x => A.lifts x (h x)) c


end SharpPeriods.IsotrivialCurves
