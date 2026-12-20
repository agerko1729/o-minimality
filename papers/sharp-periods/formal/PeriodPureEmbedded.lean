module

public import PeriodPureEmbedded.Dimension

@[expose] public section

/-! # Standard graded presentations of integral closed projective schemes -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureEmbedded
open Schemes

open Koszul SmoothProj PureProj
open PureProjective (scheme grading axes standard homogeneous generate)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {m:ℕ} {B:Type} [CommRing B] [Algebra ℂ B]
variable {X:Space} (f:X⟶scheme m) [IsClosedImmersion f.left] (i:Fin m)

variable [AlgebraicGeometry.IsIntegral X.left]

theorem presentation :∃j,IsDomain (Ring f j) ∧ Nonempty (Model (Q f j) ≅ X) ∧
    Algebra.trdeg ℂ (PureCone.Ring (Q f j))=Algebra.trdeg ℂ (Ring f j)+1:=by
  obtain ⟨j,u⟩:=nonempty f
  have:=domain f j
  exact ⟨j,this,embedded f j,dimension (Q f j) (self f j) (onto f j)⟩

structure Claims : Prop where
  projective : ∀{m:ℕ}{X:Space}(f:X⟶scheme m)[IsClosedImmersion f.left][AlgebraicGeometry.IsIntegral X.left],
    ∃j,IsDomain (Ring f j) ∧ Nonempty (Model (Q f j) ≅ X) ∧
      Algebra.trdeg ℂ (PureCone.Ring (Q f j))=Algebra.trdeg ℂ (Ring f j)+1
  dimension : ∀{I B:Type}[CommRing B][Algebra ℂ B](q:I→B){i:I},q i=1 →
    Surjective (PureNormalization.eval q) → ∀[IsDomain B],Algebra.trdeg ℂ (PureCone.Ring q)=Algebra.trdeg ℂ B+1

theorem verified : Claims where
  projective:=@presentation
  dimension:=@dimension

end SharpPeriods.PureEmbedded
