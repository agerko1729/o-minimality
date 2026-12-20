module

public import PeriodMixedInverseImage.Bifiltration

@[expose] public section

/-!
# Canonical identifications of the corresponding weight grades
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Flat cohomology germs and inverse images of transported cycles
-/

section i0germs

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
open scoped Topology
def pull (a : ∀y,MixedComparison.V P y) (x : Schemes.Point X) :=
  (base C x).symm (a (Schemes.along f x))

theorem pull_germ {x : Schemes.Point X} (a : ∀y,MixedComparison.V P y)
    (ha : a∈P.germs (Schemes.along f x)) : pull C a∈Q.germs x := by
  obtain ⟨U,hU,he⟩ := ha
  refine ⟨_,(Schemes.continuous_along f).continuousAt hU,fun γ hγ v w h => ?_⟩
  exact he (γ.map (Schemes.continuous_along f)) hγ _ _ (C.along γ h)

theorem origin {x : Schemes.Point X} (a : ∀x,MixedComparison.V Q x) (ha : a∈Q.germs x) :
    ∃ b∈P.germs (Schemes.along f x), b (Schemes.along f x) = base C x (a x) ∧
      ∀ᶠ y in 𝓝 x,b (Schemes.along f y) = base C y (a y) := by
  let K := RelativeBetti.Local.system P.space P.degree P.stable (RelativeBetti.contracts_scheme Y).joins
  let L := RelativeBetti.Local.system Q.space Q.degree Q.stable (RelativeBetti.contracts_scheme X).joins
  obtain ⟨b,hb,eq⟩ := K.onto (Schemes.along f x) (base C x (a x))
  refine ⟨b,hb,eq,?_⟩
  have e : pull C b x = a x := by rw [pull,eq,LinearEquiv.symm_apply_apply]
  filter_upwards [L.unique (pull_germ C b hb) ha e] with y hy
  exact (base C y).symm_apply_eq.mp hy

end i0germs

/-!
## Transport of pure Hodge summands, conjugation and polarization
-/

section i0pure

namespace Pure
open Hodge.Decomposition
open scoped ComplexOrder
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  (e : V ≃ₗ[ℂ] W) {n : ℕ} (S : HodgeStructure W n)

def transferred : HodgeStructure V n where
  conjugate := e.symm.toLinearMap.comp (S.conjugate.comp e.toLinearMap)
  invol x := by
    change e.symm (S.conjugate (e (e.symm (S.conjugate (e x))))) = x
    rw [LinearEquiv.apply_symm_apply,S.invol,LinearEquiv.symm_apply_apply]
  B := e.dualMap.toLinearMap.comp (S.B.comp e.toLinearMap)
  real x y := by
    change star (S.B (e x) (e y)) = S.B (e (e.symm _)) (e (e.symm _))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact S.real _ _
  symmetric x y := S.symmetric _ _
  H i := (S.H i).comap e.toLinearMap
  spans := by
    apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
    rw [Submodule.map_iSup,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
    simp only [Submodule.map_comap_eq_of_surjective e.surjective,S.spans]
  conjugation i x hx := by
    change e (e.symm (S.conjugate (e x)))∈S.H i.rev
    rw [LinearEquiv.apply_symm_apply]
    exact S.conjugation i _ hx
  pairs i j h x hx y hy := S.pairs _ _ h _ hx _ hy
  positive i x hx h := by
    change 0 < _ * S.B (e x) (e (e.symm _))
    rw [LinearEquiv.apply_symm_apply]
    exact S.positive _ _ hx (e.map_ne_zero_iff.mpr h)

theorem form (x y : V) : (transferred e S).B x y=S.B (e x) (e y) := rfl
theorem conjugate (x : V) : e ((transferred e S).conjugate x)=S.conjugate (e x) :=
  e.apply_symm_apply _

theorem tail (j : ℕ) : (transferred e S).pure.tail j=(S.pure.tail j).comap e.toLinearMap := by
  apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  change (⨆i : Fin (n+1),⨆ (_ : j ≤ i.val),(S.H i).comap e.toLinearMap).map _ = _
  simp only [Submodule.map_iSup,Submodule.map_comap_eq_of_surjective e.surjective]
  rfl
end Pure

end i0pure

/-!
## Canonical identifications of the corresponding weight grades
-/

section i0grade

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} {C : GeometricComparison.Compatible P Q f} {D : Image P} {E : Image Q}
open Hodge.Decomposition
variable {l : ℕ} {depth : Fin l → ℕ} {B : Bifiltered D.F depth} {K : Bifiltered E.F depth}
  (h : Corresponds C D E B K) (x : Schemes.Point X) (i : Fin l)
include h
theorem on_weight (j : Fin (l+1)) : weight E.identify K x j =
    (weight D.identify B (Schemes.along f x) j).comap (base C x).toLinearMap := h.W j x

def above : high E.identify K x i ≃ₗ[ℂ] high D.identify B (Schemes.along f x) i :=
  (base C x).ofSubmodules _ _ (by
    change (weight E.identify K x i.succ).map _ = _
    rw [on_weight h,Submodule.map_comap_eq_of_surjective (base C x).surjective])

theorem on_sub : sub E.identify K x i = (sub D.identify B (Schemes.along f x) i).comap (above h x i).toLinearMap := by
  ext v
  change v.val∈weight E.identify K x i.castSucc ↔ base C x v.val∈weight D.identify B _ i.castSucc
  rw [on_weight h]
  rfl

def grade : gr E.identify K x i ≃ₗ[ℂ] gr D.identify B (Schemes.along f x) i :=
  Submodule.Quotient.equiv _ _ (above h x i) (by
    rw [on_sub h,Submodule.map_comap_eq_of_surjective (above h x i).surjective])

theorem marked (v : high E.identify K x i) :
    grade h x i ((sub E.identify K x i).mkQ v) =
      (sub D.identify B (Schemes.along f x) i).mkQ (above h x i v) := rfl

theorem on_high (v) : v∈high E.identify K x i ↔ base C x v∈high D.identify B (Schemes.along f x) i :=
  SetLike.ext_iff.mp (on_weight h x i.succ) v

theorem on_class (v : MixedComparison.V Q x) : grade h x i (classOf E.identify K x i v) =
    classOf D.identify B (Schemes.along f x) i (base C x v) := by
  unfold classOf
  by_cases hv : v∈high E.identify K x i
  · rw [dite_eq_left hv,dite_eq_left ((on_high h x i v).mp hv),marked]
    rfl
  rw [dite_eq_right hv,dite_eq_right (mt (on_high h x i v).mpr hv),map_zero]

end i0grade

end
end SharpPeriods.MixedInverseImage
