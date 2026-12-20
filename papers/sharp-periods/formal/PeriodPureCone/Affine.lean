module

public import PeriodPureCone.Grading
public import PeriodPureProj.Normal

@[expose] public section

/-! # Injectivity of dehomogenization on an affine projective chart -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureCone
open Koszul SmoothProj Schemes

open Polynomial
variable {ι B : Type} [CommRing B] [Algebra ℂ B] (q : ι → B)


variable (S : Face ι) (h : ∀i∈ S.val,IsUnit (q i))

include h in
theorem unit : IsUnit (ev q (prodAt (point q) S.val)) := by
  unfold prodAt;rw [map_prod]
  exact IsUnit.prod_iff.mpr (by simpa only [evaluate] using h)

def affine : PureProj.patch (point q) S →ₐ[ℂ] B :=
  PureProj.evaluate _ _ (ev q) (unit q S h)

theorem ratio (i j : ι) (hj : j ∈ S.val) :
    affine q S h (Proj.frac ℂ (point q) S i j hj) * q j = q i := by
  simpa only [affine,evaluate] using PureProj.ratio _ S (ev q) (unit q S h) i j hj

variable [LinearOrder ι]

theorem injective : Injective (affine q S h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let p := point q
  let t := prodAt p S.val
  obtain ⟨k,r,hr,e⟩ := (Proj.degree_zero ℂ p S x.val).mp x.prop
  let v := MvPolynomial.aeval p r
  have a : v ∈ grading q (k*S.val.card) := (standard q _).le ⟨r,hr,rfl⟩
  change Proj.incl p S t ^ k * x.val = Proj.incl p S v at e
  let g : Proj.Loc p S →ₐ[ℂ] B := IsLocalization.Away.liftAlgHom _ (unit q S h)
  have b := congrArg g e
  have g_eq : g (Proj.incl p S v) = ev q v := IsLocalization.Away.lift_eq _ (unit q S h) v
  rw [map_mul,show g x.val=0 from hx,mul_zero,g_eq] at b
  have v0 := ext q a (Submodule.zero_mem _) (b.symm.trans (map_zero _).symm)
  rw [v0,map_zero] at e
  apply Subtype.ext
  exact ((IsLocalization.Away.algebraMap_isUnit t).pow k).mul_left_cancel (e.trans (mul_zero _).symm)

theorem restrict {U : Face ι} (g : S ≤ U) (v : ∀i∈U.val,IsUnit (q i)) :
    (affine q U v).comp (Proj.res ℂ (point q) g) = affine q S h := by
  apply PureProj.hom_ext
  intro i j hj
  apply (h j hj).mul_right_cancel
  rw [AlgHom.comp_apply,Proj.res_frac,ratio,ratio]

end SharpPeriods.PureCone
