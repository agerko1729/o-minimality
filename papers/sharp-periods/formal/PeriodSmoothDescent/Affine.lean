module

public import PeriodAlgebraicBundleSheet.Coordinates
public import PeriodCochains.Mayer
public import PeriodSmoothDescent.Mayer
public import PeriodSmoothDescent.Sheets

@[expose] public section

/-!
# Smooth affine comparison by successive principal restrictions
-/

namespace SharpPeriods.SmoothDescent

open Set Function AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Binary principal-open covers inside one affine scheme
-/

section dPrincipal

open Subcover
variable (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R] {t u : R}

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

/-!
## Comparison on a union from comparison on both opens and their intersection
-/

section dCube

variable {K : Type} [Field K] {A B C D A' B' C' D' : AlgebraicBundleLine.Complex K 0}
  {f : Map A B} {g : Map C D} {p : Map A C} {q : Map B D}
  {f' : Map A' B'} {g' : Map C' D'} {p' : Map A' C'} {q' : Map B' D'}
  {a : Map A A'} {b : Map B B'} {c : Map C C'} {d : Map D D'}

theorem two {x : Map A B} {y : Map A' B'} (e : Map.Commutes x y a b)
    (hx : Bijective x.h) (hy : Bijective y.h) (hb : Bijective b.h) : Bijective a.h := by
  constructor
  · exact fun u v h => hx.1 (hb.1 ((e.classes u).trans ((congrArg y.h h).trans (e.classes v).symm)))
  · intro z
    obtain ⟨w,hw⟩ := hb.2 (y.h z)
    obtain ⟨v,rfl⟩ := hx.2 w
    exact ⟨v,hy.1 ((e.classes v).symm.trans hw)⟩

theorem cube (s : Map.Commutes f g p q) (t : Map.Commutes f' g' p' q')
    (u : Map.Commutes f f' a b) (v : Map.Commutes g g' c d)
    (w : Map.Commutes p p' a c) (z : Map.Commutes q q' b d)
    (h : Bijective s.mv.h) (k : Bijective t.mv.h)
    (hb : Bijective b.h) (hc : Bijective c.h) (hd : Bijective d.h) : Bijective a.h :=
  u.source hb (two (show Map.Commutes s.cone t.cone u.cone v.cone from fun x => Prod.ext (w x.1) (z x.2))
    (s.excision h) (t.excision k) (v.relative hc hd))

end dCube

/-!
## Semialgebraic cochains on principal opens
-/

section dBasic

open AffineRings AlgebraicBundleSheet
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {s t : R}

theorem inclusion (h : s ∣ t) : basic t ⊆ basic s := by
  obtain ⟨x,rfl⟩ := h
  intro p hp
  change p (s*x) ≠ 0 at hp
  rw [map_mul] at hp
  exact left_ne_zero_of_mul hp

theorem product (x y : R) : basic (x*y) = basic x ∩ basic y := by
  ext z
  simp [basic]

variable (E : Emb R) (t x y : R)

abbrev piece := cochains E (basic t)
abbrev algebraic := total ℂ (Subcover.Loc t)
abbrev openMap {s t : R} (h : s ∣ t) : Map (piece E s) (piece E t) :=
  Cochains.cut (frame E).map (inclusion h)
abbrev localMap {s t : R} (h : s ∣ t) : Map (algebraic s) (algebraic t) :=
  pull (Subcover.enlarge ℂ h)

theorem analyticSquare : Map.Commutes (openMap E (dvd_mul_right t x)) (openMap E (overlap t x y))
    (openMap E (dvd_mul_right t y)) (openMap E (dvd_mul_right (t*x) y)) := fun _ => rfl

theorem cover (h : x+y ∣ t) : basic t ⊆ basic (t*x) ∪ basic (t*y) := by
  rw [product,product]
  intro z hz
  have he : z (x+y) ≠ 0 := inclusion h hz
  rw [map_add] at he
  by_cases hx : z x = 0
  · exact .inr ⟨hz,show z y ≠ 0 by simpa [hx] using he⟩
  · exact .inl ⟨hz,hx⟩

theorem betti (h : x+y ∣ t) : Bijective (analyticSquare E t x y).mv.h := by
  have hi : basic (t*x) ∩ basic (t*y) ⊆ basic (t*x*y) := by
    rw [product (t*x) y, product t y]
    exact fun _ he => ⟨he.1,he.2.2⟩
  exact Cochains.mayer_bijective (frame E).map
    (inclusion (dvd_mul_right (t*x) y)) (inclusion (overlap t x y))
    (inclusion (dvd_mul_right t x)) (inclusion (dvd_mul_right t y)) hi (cover t x y h)
    ((basic_open _).preimage (Cycles.Chains.incl _).continuous)
    ((basic_open _).preimage (Cycles.Chains.incl _).continuous)

end dBasic

/-!
## Smooth affine comparison by successive principal restrictions
-/

section dFamily

open AffineRings AlgebraicBundleSheet
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] (E : Emb R)

structure Family where
  atOpen : ∀ t : R, Map (algebraic t) (piece E t)
  commutes : ∀ {s t : R} (h : s ∣ t), Map.Commutes (localMap h) (openMap E h) (atOpen s) (atOpen t)

theorem full_ring : Bijective (pull (Subcover.put ℂ (1:R))).h := by
  let e := (IsLocalization.atOne R (Subcover.Loc (1:R))).restrictScalars ℂ
  have he : e.toAlgHom = Subcover.put ℂ (1:R) := by
    ext x
    exact (IsLocalization.atOne R (Subcover.Loc (1:R))).commutes x
  rw [← he]
  exact (pull e.toAlgHom).bijective (equivalent e)

abbrev whole (a : R) := Cochains.cut (frame E).map (subset_univ (basic a))

theorem full_space : Bijective (whole E 1).h := by
  have he : basic (1:R) = univ := by ext; simp [basic]
  have h (U : Set (Pt R)) (hu : U = univ) : Bijective (Cochains.cut (frame E).map (subset_univ U)).h := by
    subst U
    exact Map.bijective _ bijective_id
  exact h _ he

namespace Family
variable {E} (A : Family E) [Algebra.Smooth ℂ R]
  (h : ∀ t, Framed ℂ (Subcover.Loc t) → Bijective (A.atOpen t).h)
include h

theorem affine (t : R) : Bijective (A.atOpen t).h := by
  refine test (K := ℂ) _ h ?_ t
  intro x y b e hb hc hd
  let p := principal ℂ b x y e
  exact cube p.square (analyticSquare E b x y) (A.commutes (dvd_mul_right b x))
    (A.commutes (overlap b x y)) (A.commutes (dvd_mul_right b y)) (A.commutes (dvd_mul_right (b*x) y))
    p.mayer (betti E b x y e) hb hc hd

theorem comparison (f : Map (total ℂ R) (cochains E univ))
    (hf : Map.Commutes (pull (Subcover.put ℂ (1:R))) (whole E 1) f (A.atOpen 1)) : Bijective f.h :=
  two hf full_ring (full_space E) (A.affine h _)

end Family

end dFamily

end
end SharpPeriods.SmoothDescent
