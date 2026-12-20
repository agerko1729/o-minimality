module

public import PeriodAlgebraicBundleDiagram.Dual

@[expose] public section

/-! # Smooth affine diagram comparison and Gauss–Manin arithmetic -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
namespace Rings
variable (S : Rings K G) (E : S.Presentation) (k : ℕ)
def read := (Evaluation.pairing S.square k).comp (S.comparison E)
def pair := (S.read E k).comp (S.abs.H k).subtype
theorem marks (x) : (Evaluation.P S.space S.square).mark k (S.comparison E x) =
    S.comparison E (S.abs.grade.mark k x) := by
  apply (S.captures E).1
  rw [← ((S.tame E).preserve S.square).commutes,S.determines,S.determines,(S.preserve E).commutes]
def graded : S.abs.H k →ₗ[ℂ] (Evaluation.P S.space S.square).H k :=
  (S.comparison E).restrict fun x hx => (Grade.mem _ _ _).mpr (by
    rw [S.marks,(S.abs.grade.mem _ _).mp hx])
theorem graded_bijective [∀i,Algebra.Smooth ℂ (S.R i)] : Bijective (S.graded E k) := by
  refine ⟨fun x y h => Subtype.ext ((S.compares E).1 (congrArg Subtype.val h)),?_⟩
  rintro ⟨v,y,hy⟩
  obtain ⟨x,rfl⟩ := (S.compares E).2 y
  exact ⟨S.abs.grade.at' k x,Subtype.ext ((S.marks E k x).symm.trans hy)⟩
theorem perfect [∀i,Algebra.Smooth ℂ (S.R i)] : Bijective (S.pair E k) :=
  (Evaluation.perfect S.square k).bijective.comp (S.graded_bijective E k)
end Rings

structure Claims : Prop where
  comparison : ∀ (K : Type) [CommRing K] [Algebra ℂ K] (G : Diagram.Shape) (S : Rings K G)
    [∀i,Algebra.Smooth ℂ (S.R i)] (E : S.Presentation) (k : ℕ),Bijective (S.pair E k)
  arithmetic : ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K]
    (G : Diagram.Shape) (S : Rings K G) [∀i,Algebra.Smooth K (S.R i)]
    (n : ℕ) (T : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ),
    let h := S.smooth T
    (S.family T h).Regular ∧ AlgebraicBundleNode.Regular ((S.respects T h).operators k)
theorem verified : Claims where
  comparison _ _ _ _ S _ E k := S.perfect E k
  arithmetic _ _ _ _ _ S _ _ T k := ⟨S.regular T _,(S.respects T _).regular k (S.regular T _)⟩

end SharpPeriods.AlgebraicBundleDiagram
