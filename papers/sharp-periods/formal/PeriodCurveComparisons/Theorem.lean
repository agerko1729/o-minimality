module

public import PeriodCurveComparisons.Criterion

@[expose] public section

/-!
# Recovery of functorial mixed structures from smaller marked schemes
-/

noncomputable section

namespace SharpPeriods.CurveComparisons

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open DeligneMarked (Mark arrow)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Small curves)
open DeligneExceptional (pair)
open DeligneGeometry (Mixed)
open RelativeBetti (pull)
open SaitoExact (RationalMap)
open MixedProducts (Generates Separates)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open scoped Schemes Classical Topology
set_option autoImplicit false

structure Claims : Prop where
  construct : ∀{k}(S:Theory k)(A:Site),Enclosed S A → ∃! X,Agrees S A X
  separate : ∀{k}(S:Theory k)(A:Site),Detected S A → ((∃! X,Agrees S A X) ↔ Images S A)
  span : ∀{k}(S:Theory k)(A:Site),Spanned S A → ((∃! X,Agrees S A X) ↔ Kernels S A)
  remains : ∀{k}(S:Theory k),Extends S (extend S)
  compares : ∀{k}(S T:Theory k),Extends S T → ∀{A:Site}(a:A∈T.objects)(b:Enclosed S A),
    T.mixed ⟨A,a⟩=mixed b
  curves : ∀(k:ℕ){A B:Site}(f:A.Map B)(a:Enclosed (curve k) A)(b:Enclosed (curve k) B),
    (mixed b).Maps (mixed a) (f.betti k)

theorem verified : Claims := ⟨fun _ _ => canonical,fun _ _ => criterion,fun _ _ => quotient,
  extends_initial,fun _ _ t _ => identifies t,fun _ _ _ => natural⟩


end SharpPeriods.CurveComparisons
