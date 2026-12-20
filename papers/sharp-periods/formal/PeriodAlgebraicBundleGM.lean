module

public import PeriodAlgebraicBundleGM.Frame

@[expose] public section

/-! # The Gauss–Manin action and principal freeness -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGM

open AlgebraicBundleLine AlgebraicBundleGrowth AlgebraicBundleNode
variable {n : ℕ} {A C : System}
def Claims := ∀ (n : ℕ) (B : Type) [CommRing B] [Algebra ℂ B]
    (D : Coframe.Coordinates ℂ B (Fin n)) (A C : System) (F : Family D A C),
  (∀ i (v : A.E) (u : V n A) (h : F.O.Witness v u), F.operators.d i (F.O.cls h) = F.O.next h i) ∧
  (∀ (A' C' : System) (G : Family D A' C') (p : Map A A') (q : Map C C'),
    F.Compatible G p q → AlgebraicBundlePush.Linear F.operators G.operators q.h) ∧
  ∀ [IsDomain B] [Algebra.Smooth ℂ B], F.Regular → Nonempty F.Frame
theorem verified : Claims := fun _ _ _ _ _ _ _ F =>
  ⟨fun i _ _ h => F.O.apply i h,fun _ _ _ _ _ e => e.relates.linear,fun h => F.framed h⟩

end SharpPeriods.AlgebraicBundleGM
