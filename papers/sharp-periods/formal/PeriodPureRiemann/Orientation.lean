module

public import PeriodPureRiemann.Sign

@[expose] public section

/-! # Orientations of rank-one integral homology and signed cup products -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRiemann
open RationalHodge FiniteHodge PureDegeneration PureRotation

open RelativeBetti CategoryTheory PureCup PureDisk
variable {X : TopCat.{0}}
abbrev Z2 (X : TopCat.{0}) := HZ (P X) 2

abbrev image (z:Z2 X) := inc (P X) 2 z
def Primitive (z:Z2 X) := image z ≠ 0 ∧ ∀w:Z2 X,∃k:ℤ, image w=(k:ℂ) • image z

theorem generator [Module.Finite ℤ (Z2 X)] (hr:Module.finrank ℂ (PureCup.V X 2)=1) :
    ∃z:Z2 X,Primitive z := by
  obtain ⟨n,b,u,eu,eb⟩:=DeligneRational.integral_basis (universal (P X) 2)
  have hn:n=1:=by
    change Module.finrank ℂ (Module.Dual ℂ (H (P X) 2))=1 at hr
    rwa [Subspace.dual_finrank_eq,Module.finrank_eq_card_basis b,Fintype.card_fin] at hr
  subst n
  refine ⟨u 0,by rw [image,eu];exact b.ne_zero _,fun w=>?_⟩
  obtain ⟨a,ha⟩:=eb w
  rw [Fin.sum_univ_one,←eu] at ha
  exact ⟨_,ha.symm⟩

theorem Primitive.neg {z:Z2 X} (h:Primitive z) : Primitive (-z) := by
  refine ⟨?_,fun w=>?_⟩
  · simpa only [image,map_neg,neg_ne_zero] using h.1
  obtain ⟨a,ha⟩:=h.2 w
  exact ⟨-a,by rw [ha,Int.cast_neg,show image (-z) = -image z from map_neg _ z,neg_smul,smul_neg,neg_neg]⟩

theorem Primitive.choices {z w:Z2 X} (h:Primitive z) (g:Primitive w) :
    image w = image z ∨ image w = -image z := by
  obtain ⟨a,ha⟩:=h.2 w
  obtain ⟨b,hb⟩:=g.2 z
  rw [ha,smul_smul,←Int.cast_mul] at hb
  have e:(b*a:ℤ)=1:=Int.cast_injective (α:=ℂ) (by
    rw [Int.cast_one]
    exact smul_left_injective ℂ h.1 (hb.symm.trans (one_smul _ _).symm))
  rw [mul_comm] at e
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e with e | e
  · left;simpa [e] using ha
  right;simpa [e] using ha

def eval (z:Z2 X) : PureCup.V X 2 →ₗ[ℂ] ℂ := LinearMap.applyₗ (image z)

theorem Primitive.detect {z:Z2 X} (h:Primitive z) : Injective (eval z) := by
  intro x y e
  apply RelativeBetti.ext _ _ RelativeBetti.C
  intro w
  obtain ⟨a,ha⟩:=h.2 w
  change x (image w)=y (image w)
  rw [ha,map_smul,map_smul]
  exact congrArg ((a:ℂ) • ·) e

def pair (z:Z2 X) : Bil (PureCup.V X 1) := (LinearMap.compRight ℂ (eval z)).comp (cup X)

theorem pair_eq (z:Z2 X) (x y:PureCup.V X 1) : pair z x y=cup X x y (image z) := rfl

theorem negative (z:Z2 X) : pair (-z)= -pair z := by
  ext x y
  simp [pair_eq,image]

theorem skew (z:Z2 X) (x y:PureCup.V X 1) : pair z x y = -pair z y x := by
  exact congrArg (eval z) (PureCup.anti x y)

theorem real (z:Z2 X) (x y:PureCup.V X 1) :
    star (pair z x y) = pair z (conjugation X 1 x) (conjugation X 1 y) := by
  simp only [pair_eq,←PureCup.reality]
  exact (action_eval conj _ z).symm

end SharpPeriods.PureRiemann
