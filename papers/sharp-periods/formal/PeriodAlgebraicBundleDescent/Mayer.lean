module

public import PeriodAlgebraicBundleRelative
public import PeriodSmoothDescent.Affine

@[expose] public section

/-! # Relative Mayer–Vietoris on principal affine covers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDescent
open AlgebraicBundleLine AlgebraicBundleRelative
section dSquare


open DeRham
variable {K A B : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

def Away (f : A →ₐ[K] B) (a : A) := Localization.Localizes f (Submonoid.powers a)

namespace Away
variable {f : A →ₐ[K] B} {a : A} (h : Away f a) (n : ℕ)
include h

theorem lift (v : Omega K B n) : ∃ k x, f a ^ k • v = DeRham.pull f n x := by
  let := Localization.action f
  have := Localization.tower f
  have : IsLocalization.Away a B := h
  let p := Localization.linear K A B n
  have : IsLocalizedModule (Submonoid.powers a) p := Localization.localized _ _ _ n _
  obtain ⟨⟨x,r,hr⟩,hx⟩ := IsLocalizedModule.surj (Submonoid.powers a) p v
  obtain ⟨k,rfl⟩ := hr
  refine ⟨k,x,?_⟩
  rw [← map_pow,show f (a^k) = algebraMap A B (a^k) from rfl,IsScalarTower.algebraMap_smul]
  exact hx

theorem kill {u v : Omega K A n} (he : DeRham.pull f n u = DeRham.pull f n v) :
    ∃ k, a^k • u = a^k • v := by
  let := Localization.action f
  have := Localization.tower f
  have : IsLocalization.Away a B := h
  let p := Localization.linear K A B n
  have : IsLocalizedModule (Submonoid.powers a) p := Localization.localized _ _ _ n _
  obtain ⟨⟨r,hr⟩,hx⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) (f := p) he
  obtain ⟨k,rfl⟩ := hr
  exact ⟨k,hx⟩
end Away

variable {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]

structure Square (f : A →ₐ[K] B) (g : A →ₐ[K] C) (u : B →ₐ[K] D) (v : C →ₐ[K] D) (x y : A) : Prop where
  comm : u.comp f = v.comp g
  left : Away f x
  right : Away g y
  up : Away u (f y)
  down : Away v (g x)
  coprime : IsCoprime x y

namespace Square
variable {f : A →ₐ[K] B} {g : A →ₐ[K] C} {u : B →ₐ[K] D} {v : C →ₐ[K] D} {x y : A}
  (H : Square f g u v x y)
include H

theorem flip : Square g f v u y x := ⟨H.comm.symm,H.right,H.left,H.down,H.up,H.coprime.symm⟩

theorem eval (a : A) : u (f a) = v (g a) := DFunLike.congr_fun H.comm a

theorem form (n : ℕ) (w : Omega K A n) : DeRham.pull u n (DeRham.pull f n w) = DeRham.pull v n (DeRham.pull g n w) := by
  rw [← pull_comp,← pull_comp,H.comm]

theorem one (n : ℕ) (a b : Omega K A n) (hf : DeRham.pull f n a = DeRham.pull f n b)
    (hg : DeRham.pull g n a = DeRham.pull g n b) : a = b := by
  obtain ⟨i,hi⟩ := H.left.kill n hf
  obtain ⟨j,hj⟩ := H.right.kill n hg
  obtain ⟨c,d,h⟩ := H.coprime.pow (m := i) (n := j)
  have he := congrArg₂ (fun z w : Omega K A n => c • z + d • w) hi hj
  simpa only [smul_smul,← add_smul,h,one_smul] using he

end Square

end dSquare

/-!
## Short exactness for two comaximal localizations
-/

section dGlue

namespace Square
open DeRham
variable {K A B C D : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  {f : A →ₐ[K] B} {g : A →ₐ[K] C} {u : B →ₐ[K] D} {v : C →ₐ[K] D} {x y : A}
  (H : Square f g u v x y) (n : ℕ)
include H

theorem half (a : Omega K B n) (b : Omega K C n) (h : DeRham.pull u n a = DeRham.pull v n b) :
    ∃ k w, DeRham.pull f n w = f (x^k) • a ∧ DeRham.pull g n w = g (x^k) • b := by
  obtain ⟨k,w,hw⟩ := H.left.lift n a
  rw [← map_pow] at hw
  have he : DeRham.pull v n (DeRham.pull g n w) = DeRham.pull v n (g (x^k) • b) := by
    rw [← H.form,← hw,pull_smul,pull_smul,H.eval,h]
  obtain ⟨j,hj⟩ := H.down.kill n he
  rw [← map_pow] at hj
  refine ⟨j+k,x^j • w,?_,?_⟩
  · rw [pull_smul,← hw,smul_smul,← map_mul,← pow_add]
  · rw [pull_smul,hj,smul_smul,← map_mul,← pow_add]

theorem glue (a : Omega K B n) (b : Omega K C n) (h : DeRham.pull u n a = DeRham.pull v n b) :
    ∃ w, DeRham.pull f n w = a ∧ DeRham.pull g n w = b := by
  obtain ⟨k,w,hf,hg⟩ := H.half n a b h
  obtain ⟨l,z,hg',hf'⟩ := H.flip.half n b a h.symm
  obtain ⟨c,d,he⟩ := H.coprime.pow (m := k) (n := l)
  refine ⟨c • w + d • z,?_,?_⟩
  · rw [map_add,pull_smul,pull_smul,hf,hf',smul_smul,smul_smul,← add_smul,← map_mul,← map_mul,
      ← map_add,he,map_one,one_smul]
  · rw [map_add,pull_smul,pull_smul,hg,hg',smul_smul,smul_smul,← add_smul,← map_mul,← map_mul,
      ← map_add,he,map_one,one_smul]

theorem onto (w : Omega K D n) : ∃ a b, DeRham.pull u n a - DeRham.pull v n b = w := by
  obtain ⟨k,a,ha⟩ := H.up.lift n w
  obtain ⟨l,b,hb⟩ := H.down.lift n w
  obtain ⟨c,d,he⟩ := H.coprime.symm.pow (m := k) (n := l)
  refine ⟨f c • a,-(g d • b),?_⟩
  rw [map_neg,sub_neg_eq_add,pull_smul,pull_smul,← ha,← hb,smul_smul,smul_smul,← add_smul,H.eval,H.eval]
  have ht := congrArg (v.comp g) he
  simp only [map_add,map_mul,map_pow,map_one,AlgHom.comp_apply] at ht
  rw [ht,one_smul]

end Square

end dGlue

/-!
## Mayer–Vietoris for principal affine de Rham complexes
-/

section dAlgebraic

namespace Square
variable {K A B C D : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [Algebra ℂ D]
  [IsScalarTower ℂ K A] [IsScalarTower ℂ K B] [IsScalarTower ℂ K C] [IsScalarTower ℂ K D]
  {f : A →ₐ[K] B} {g : A →ₐ[K] C} {u : B →ₐ[K] D} {v : C →ₐ[K] D} {x y : A}
  (H : Square f g u v x y)
include H

theorem square : Map.Commutes (morph f) (morph v) (morph g) (morph u) :=
  fun w => funext fun n => H.form n (w n)

theorem mayer : Bijective H.square.mv.h := by
  apply Cochains.exact_cone
  · rintro ⟨a,b⟩ he
    change (morph u).f a - (morph v).f b = 0 at he
    choose w hw hw' using fun n => H.glue n (a n) (b n) (sub_eq_zero.mp (congrFun he n))
    exact ⟨w,Prod.ext (funext hw) (funext hw')⟩
  · intro w
    choose a b he using fun n => H.onto n (w n)
    exact ⟨(a,b),funext he⟩
  · intro a b he
    exact funext fun n => H.one n _ _ (congrFun (congrArg Prod.fst he) n) (congrFun (congrArg Prod.snd he) n)

end Square


end dAlgebraic
section dPrincipal


open Subcover
variable (K : Type) [CommRing K] {R : Type} [CommRing R] [Algebra K R] {t u : R}

theorem away (d : t ∣ u) {x : R} (h : u = t*x) : Away (enlarge K d) (put K t x) := by
  subst u
  let S := Loc t
  let T := Loc (algebraMap R S x)
  let D := Loc (t*x)
  have : IsLocalization.Away (t*x) T := IsLocalization.Away.mul' S T t x
  let e := IsLocalization.algEquiv (Submonoid.powers (t*x)) T D
  let f := enlarge K d
  have he : (e.toRingEquiv.toRingHom.comp (algebraMap S T)) = f.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    ext a
    change e (algebraMap S T (algebraMap R S a)) = f (put K t a)
    rw [← IsScalarTower.algebraMap_apply R S T,e.commutes]
    exact (DFunLike.congr_fun (enlarge_comp K d) a).symm
  let := Localization.action f
  let g : T ≃ₐ[S] D := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (DFunLike.congr_fun he)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (algebraMap R S x)) g

theorem coprime {x y : R} (h : x+y ∣ t) : IsCoprime (put K t x) (put K t y) := by
  have hu : IsUnit (put K t (x+y)) := IsLocalization.Away.isUnit_of_dvd t h
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  exact ⟨a,a,by rw [← mul_add,← map_add,mul_comm,ha]⟩

variable (t x y : R)
theorem overlap : t*y ∣ t*x*y := ⟨x,mul_right_comm _ _ _⟩

theorem principal (h : x+y ∣ t) : Square (enlarge K (dvd_mul_right t x)) (enlarge K (dvd_mul_right t y))
    (enlarge K (dvd_mul_right (t*x) y)) (enlarge K (overlap t x y)) (put K t x) (put K t y) := by
  refine ⟨by rw [enlarge_chain,enlarge_chain],
    away K (dvd_mul_right t x) (x := x) rfl,away K (dvd_mul_right t y) (x := y) rfl,?_,?_,coprime K h⟩
  · rw [show enlarge K (dvd_mul_right t x) (put K t y) = put K (t*x) y from
      DFunLike.congr_fun (enlarge_comp K (dvd_mul_right t x)) y]
    exact away K (dvd_mul_right (t*x) y) (x := y) rfl
  · rw [show enlarge K (dvd_mul_right t y) (put K t x) = put K (t*y) x from
      DFunLike.congr_fun (enlarge_comp K (dvd_mul_right t y)) x]
    exact away K (overlap t x y) (x := x) (mul_right_comm _ _ _)


end dPrincipal

end SharpPeriods.AlgebraicBundleDescent
