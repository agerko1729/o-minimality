module

public import PeriodMixedInverseImage.Grade

@[expose] public section

/-!
# The induced rational realization and integral lattice tests
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## The actual polarization on an inverse image and its local constancy
-/

section i0polar

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} {C : GeometricComparison.Compatible P Q f} {D : Image P} {E : Image Q}
open Hodge.Decomposition
variable {l : ℕ} {depth : Fin l → ℕ} {B : Bifiltered D.F depth} {K : Bifiltered E.F depth}
  (h : Corresponds C D E B K) (x : Schemes.Point X) (i : Fin l)
variable (t : Graded D.identify B)
open scoped Topology

def polarized := Pure.transferred (grade h x i) (t.H (Schemes.along f x) i)

theorem pairing (v w : MixedComparison.V Q x) :
    (polarized h x i t).B ((polarized h x i t).conjugate (classOf E.identify K x i v))
      (classOf E.identify K x i w) =
      (t.H (Schemes.along f x) i).B ((t.H (Schemes.along f x) i).conjugate
      (classOf D.identify B (Schemes.along f x) i (base C x v)))
      (classOf D.identify B (Schemes.along f x) i (base C x w)) := by
  rw [polarized,Pure.form,Pure.conjugate,on_class,on_class]

def graded : Graded E.identify K where
  first x := by rw [on_weight h,t.first,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr (base C x).injective]
  last x := by rw [on_weight h,t.last,Submodule.comap_top]
  H x i := polarized h x i t
  induced x i j hj v := by
    rw [h.H i j x,polarized,Pure.tail]
    change base C x v.val∈(B.H i j).space D.identify (Schemes.along f x) ↔
      grade h x i ((sub E.identify K x i).mkQ v)∈(t.H _ i).pure.tail j
    rw [marked]
    exact t.induced _ _ j hj (above h x i v)
  flat i x a ha b hb hx hy := by
    obtain ⟨v,hv,ev,tv⟩ := origin C a ha
    obtain ⟨w,hw,ew,tw⟩ := origin C b hb
    have h₁ : v (Schemes.along f x)∈high D.identify B (Schemes.along f x) i := by
      rw [ev];exact (on_high h _ _ _).mp hx
    have h₂ : w (Schemes.along f x)∈high D.identify B (Schemes.along f x) i := by
      rw [ew];exact (on_high h _ _ _).mp hy
    have ht := (Schemes.continuous_along f).continuousAt.eventually (t.flat i _ v hv w hw h₁ h₂)
    filter_upwards [tv,tw,ht] with y ev' ew' h'
    rw [pairing,pairing,←ev,←ew,←ev',←ew']
    exact h'

theorem polarization : (graded h t).H x i = Pure.transferred (grade h x i) (t.H (Schemes.along f x) i) := rfl

end i0polar

/-!
## The induced rational realization and integral lattice tests
-/

section i0Q

section
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  {U : Submodule ℂ V} {T : Submodule ℂ W} (e : V ≃ₗ[ℂ] W)
  {J : Set V} {K : Set W}

theorem rational_weight (r : RationalHodge.Agrees e J K) (h : RationalHodge.Agrees e U T)
    (a : RationalHodge.Rational K T) : RationalHodge.Rational J U := by
  let g := RationalHodge.restrict e h
  have eq : g '' RationalHodge.within J U = RationalHodge.within K T := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (r u.val).mpr hu
    obtain ⟨u,rfl⟩ := g.surjective v
    exact fun hv => ⟨u,(r u.val).mp hv,rfl⟩
  unfold RationalHodge.Rational
  apply Submodule.map_injective_of_injective (f := g.toLinearMap) g.injective
  rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr g.surjective]
  exact (congrArg (Submodule.span ℂ) eq).trans a
end

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} {C : GeometricComparison.Compatible P Q f} {D : Image P} {E : Image Q}
open Hodge.Decomposition
variable {l : ℕ} {depth : Fin l → ℕ} {B : Bifiltered D.F depth} {K : Bifiltered E.F depth}
  (h : Corresponds C D E B K) (x : Schemes.Point X) (i : Fin l)
variable (t : Graded D.identify B)
open MixedComparison (data)
open RationalHodge (Agrees fractions RationalData)

def Rational (C : GeometricComparison.Compatible P Q f) :=
  ∀x,Agrees (base C x) (fractions (Q.lattice.carrier x)) (fractions (P.lattice.carrier (Schemes.along f x)))
def Integral (C : GeometricComparison.Compatible P Q f) :=
  ∀x,Agrees (base C x) (Q.lattice.carrier x) (P.lattice.carrier (Schemes.along f x))
theorem Integral.rational (r : Integral C) : Rational C := fun x => RationalHodge.agrees_fractions _ (r x)

include h in
theorem weight_match (j : Fin (l+1)) :
    Agrees (base C x) (weight E.identify K x j) (weight D.identify B (Schemes.along f x) j) :=
  fun v => (SetLike.ext_iff.mp (on_weight h x j) v).symm

theorem at_rational (r : Rational C) :
    Agrees (grade h x i) (RationalHodge.Q (data (graded h t)) x i)
      (RationalHodge.Q (data t) (Schemes.along f x) i) :=
  RationalHodge.maps (base C x) (weight_match h x i.castSucc) (weight_match h x i.succ) (r x)

theorem at_integral (r : Integral C) :
    Agrees (grade h x i) (RationalHodge.Z (data (graded h t)) x i)
      (RationalHodge.Z (data t) (Schemes.along f x) i) :=
  RationalHodge.maps (base C x) (weight_match h x i.castSucc) (weight_match h x i.succ) (r x)

theorem rational (r : Rational C) (hr : RationalData (data t)) : RationalData (data (graded h t)) where
  rational x i := rational_weight _ (r x) (weight_match h x i) (hr.rational _ i)
  conjugation x i v hv := (grade h x i).injective
    ((Pure.conjugate _ _ v).trans (hr.conjugation _ _ _ ((at_rational h x i t r v).mpr hv)))
  values x i v hv w hw :=
    hr.values _ _ _ ((at_rational h x i t r v).mpr hv) _ ((at_rational h x i t r w).mpr hw)

theorem integral_value (r : Integral C) (a : ℕ) (ha : RationalHodge.Scaled (data t) (Schemes.along f x) a) :
    RationalHodge.Scaled (data (graded h t)) x a :=
  fun i v hv w hw => ha i _ ((at_integral h x i t r v).mpr hv) _ ((at_integral h x i t r w).mpr hw)

end i0Q

end
end SharpPeriods.MixedInverseImage
