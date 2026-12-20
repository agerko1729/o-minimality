module

public import PeriodPureProjection.Torus

@[expose] public section

/-! # Compatible module bases for a projected curve -/

noncomputable section
open Set
open Function (Injective Surjective)
open scoped Classical
namespace SharpPeriods.PureProjection
open PureNormalization (Poly eval System)
open PureCurve (P L)
variable {I R:Type} [CommRing R] [Algebra ℂ R] (p:I→R) (i j:I)

open PureProj (patch join left right)
open SmoothProj (basic prod_basic)
open Koszul (Face prodAt)
variable [LinearOrder I]

variable {p i j} [IsDomain R]
namespace Direction
variable (h:Direction p i j)
include h

theorem awayW :
    letI:=alg p i j
    letI:=laur p i j
    PureExtension.Away PureCurve.incl (f p i j) :=by
  let _:=alg p i j
  let _:=laur p i j
  refine ⟨DFunLike.congr_fun (squareW p i j),restrict (left i j) h.joint.2,fun y=>?_⟩
  change Proj.Cleared _ (a p i j Polynomial.X) y
  rw [a,Polynomial.aeval_X]
  exact clear p i j _ (cases i j) y

theorem awayE :
    letI:=alg p j i
    letI:=laur p i j
    PureExtension.Away PureCurve.reverse (g p i j) :=by
  let _:=alg p j i
  let _:=laur p i j
  refine ⟨DFunLike.congr_fun (squareE p i j),restrict (right i j) h.joint.2,fun y=>?_⟩
  change Proj.Cleared _ (a p j i Polynomial.X) y
  rw [a,Polynomial.aeval_X]
  exact clear p j i _ (fun _ z=>(cases i j _ z).symm) y

theorem bases [Finite I]:
    letI:=alg p i j
    letI:=alg p j i
    letI:=laur p i j
    Nonempty (PureSerre.Raw (f p i j) (g p i j) (Fin (Module.finrank P (W p i)))):=by
  let _:=alg p i j
  let _:=alg p j i
  let _:=laur p i j
  have:=h.side.1
  have:=h.flip.side.1
  have:=h.finite
  have:=h.flip.finite
  have : FaithfulSMul P (W p i):=(faithfulSMul_iff_algebraMap_injective _ _).mpr h.faithful
  have : FaithfulSMul P (W p j):=(faithfulSMul_iff_algebraMap_injective _ _).mpr h.flip.faithful
  exact ⟨PureExtension.raw h.awayW h.awayE⟩

end Direction
end SharpPeriods.PureProjection
