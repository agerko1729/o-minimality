module

public import PeriodAlgebraicPairs.Points
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

/-!
# Complex points of a principal open

No finite-type hypothesis is needed for the
pointwise topology. Each coordinate of the
inverse is a single fraction.
-/

noncomputable section

set_option autoImplicit false

open Set Topology
open scoped Classical

namespace SharpPeriods.AffineRings

variable {A : Type} [CommRing A] [Algebra ℂ A]

def basic (b : A) : Set (Point A) := {p | p b ≠ 0}

theorem basic_open (b : A) : IsOpen (basic b) := isOpen_ne_fun (continuous_eval _) continuous_const

namespace Away

variable (b : A) (B : Type) [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    [IsLocalization.Away b B]

def forward (x : Point B) : basic b :=
  ⟨x.comp (IsScalarTower.toAlgHom ℂ A B), (IsLocalization.Away.algebraMap_isUnit b).map x |>.ne_zero⟩

def backward (x : basic b) : Point B :=
  IsLocalization.Away.liftAlgHom b (isUnit_iff_ne_zero.mpr x.2)

theorem backward_apply (x : basic b) (a : A) : backward b B x (algebraMap A B a) = x.val a :=
  IsLocalization.Away.lift_eq b (isUnit_iff_ne_zero.mpr x.2) a

theorem formula (x : basic b) {z : B} {n : ℕ} {a : A} (h : z * algebraMap A B b ^ n = algebraMap A B a) :
    backward b B x z = x.val a / (x.val b)^n := by
  apply (eq_div_iff (pow_ne_zero _ x.2)).mpr
  have he := congrArg (backward b B x) h
  rwa [map_mul,map_pow,backward_apply,backward_apply] at he

theorem backward_continuous : Continuous (backward b B) := by
  refine (continuous_iff _).mpr fun z => ?_
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj b z
  simp only [formula b B _ h]
  exact ((continuous_eval a).comp continuous_subtype_val).div
    (((continuous_eval b).comp continuous_subtype_val).pow _) (fun x => pow_ne_zero _ x.2)

def homeo : Point B ≃ₜ basic b where
  toFun := forward b B
  invFun := backward b B
  left_inv x := by
    apply AlgHom.ext
    intro z
    obtain ⟨n,a,h⟩ := IsLocalization.Away.surj b z
    rw [formula b B _ h]
    symm
    apply (eq_div_iff (pow_ne_zero _ (forward b B x).2)).mpr
    have he := congrArg x h
    rwa [map_mul,map_pow] at he
  right_inv x := Subtype.ext (AlgHom.ext fun a => backward_apply b B x a)
  continuous_toFun := (continuous_pre (IsScalarTower.toAlgHom ℂ A B)).subtype_mk _
  continuous_invFun := backward_continuous b B

include b in
theorem embedding : IsOpenEmbedding (fun x : Point B => x.comp (IsScalarTower.toAlgHom ℂ A B)) :=
  (basic_open b).isOpenEmbedding_subtypeVal.comp (homeo b B).isOpenEmbedding

theorem range_eq : range (fun x : Point B => x.comp (IsScalarTower.toAlgHom ℂ A B)) = basic b :=
  (range_comp _ _).trans (by rw [(homeo b B).surjective.range_eq,image_univ,Subtype.range_val])

end Away
end SharpPeriods.AffineRings