module

public import PeriodPureProj.Scheme

@[expose] public section

/-! # Evaluation and extensionality in normalized affine ratio rings -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProj
open Koszul SmoothProj Schemes

variable {ι R B : Type} [LinearOrder ι] [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
  (p : ι → R) (S : Face ι)

def evaluate (f : R →ₐ[ℂ] B) (h : IsUnit (f (prodAt p S.val))) : patch p S →ₐ[ℂ] B :=
  (IsLocalization.Away.liftAlgHom _ h).comp (Proj.chart ℂ p S).val

omit [LinearOrder ι] in
theorem ratio (f : R →ₐ[ℂ] B) (h : IsUnit (f (prodAt p S.val))) (i j) (hj : j ∈ S.val) :
    evaluate p S f h (Proj.frac ℂ p S i j hj) * f (p j) = f (p i) := by
  let v : Proj.Loc p S →ₐ[ℂ] B := IsLocalization.Away.liftAlgHom _ h
  have he (k : ι) : v (Proj.coord p S k) = f (p k) := IsLocalization.Away.lift_eq _ h (p k)
  change v (Proj.ratio p S i j hj) * _ = _
  rw [←he,←he,←map_mul,Proj.clear]

omit [LinearOrder ι] in
theorem normalized (f : R →ₐ[ℂ] B) (h : IsUnit (f (prodAt p S.val))) (i j) (hj : j ∈ S.val)
    (he : f (p j) = 1) : evaluate p S f h (Proj.frac ℂ p S i j hj) = f (p i) := by
  simpa only [he,mul_one] using ratio p S f h i j hj

omit [LinearOrder ι] in
theorem hom_ext (f g : patch p S →ₐ[ℂ] B)
    (h : ∀ i j (hj : j ∈ S.val), f (Proj.frac ℂ p S i j hj) = g (Proj.frac ℂ p S i j hj)) : f=g := by
  apply AlgHom.ext
  refine Proj.induction ℂ p S (P:=fun z => f z = g z) h (fun x => ?_)
    (fun _ _ a b => ?_) (fun _ _ a b => ?_)
  · rw [f.commutes,g.commutes]
  · rw [map_add,map_add,a,b]
  rw [map_mul,map_mul,a,b]

omit [LinearOrder ι] in
theorem pivot_ext (f g : patch p S →ₐ[ℂ] B) (j) (hj : j ∈ S.val)
    (h : ∀i, f (Proj.frac ℂ p S i j hj) = g (Proj.frac ℂ p S i j hj)) : f=g := by
  apply hom_ext
  intro i k hk
  let x := Proj.frac ℂ p S k j hj
  let y := Proj.frac ℂ p S j k hk
  have eq : x*y = 1 := (Proj.frac_mul ..).trans (Proj.frac_self ..)
  have a : IsUnit x := IsUnit.of_mul_eq_one y eq
  apply (a.map f).mul_right_cancel
  change f _ * f x = g _ * f x
  rw [←map_mul,show f x = g x from h k,←map_mul]
  unfold x
  rw [Proj.frac_mul]
  exact h i

end SharpPeriods.PureProj
