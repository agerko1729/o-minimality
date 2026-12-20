module

public import PeriodIsotrivialCurves.Split

@[expose] public section

/-!
# Arbitrary finite étale markings without a bound on the fiber size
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
variable [IsFinite (P.i ≫ P.p).left] [Etale (P.i ≫ P.p).left]
  {M : DeligneStrata.Structure P} (m : System P M)

include d m
theorem above (x : S.left) : SaitoDescent.Above M (start P.degree) (length P.degree) x := by
  obtain ⟨j,s⟩ := OrderedMarks.covers (P.i ≫ P.p) x
  let A := OrderedMarks.split (P.i ≫ P.p) j
  have g := smooth A.g
  have := finite P A.g
  have := compact P A.g
  obtain ⟨h,N,v,b⟩ := upstairs P d A
  exact ⟨_,g,_,_,inferInstance,matching P A.g h,N,s,IntrinsicFibers.compatible P A.g h m v,b⟩

theorem product (r : DeligneSystems.Realized M (start P.degree) (length P.degree)) :
    DeligneSystems.Admissible M (start P.degree) (length P.degree) :=
  SaitoDescent.many M isOpen_univ dense_univ (fun x _ => above P d m x) r


end SharpPeriods.IsotrivialCurves
