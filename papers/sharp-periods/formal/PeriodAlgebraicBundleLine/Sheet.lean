module

public import PeriodAlgebraicBundleNode

@[expose] public section

/-! # An affine coordinate sheet and its polynomial graph -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleResidue MvPolynomial
variable (K R I : Type) [Field K] [CommRing R] [Algebra K R]

/-- A closed sheet in affine space, with invertible coordinate Jacobian. -/
structure Sheet where
  frame : Coframe.Coordinates K R I
  A : Type
  [finite : Fintype A]
  chart : Chart frame A
  onto : Surjective (MvPolynomial.aeval chart.z : MvPolynomial A K →ₐ[K] R)
  solutions : ∀ (z : A → K), (∀ i ∉ range chart.label, MvPolynomial.eval z (chart.q i) = 0) →
    ∃ f : R →ₐ[K] K, f ∘ chart.z = z

attribute [instance] Sheet.finite

namespace Sheet
variable {K R I} (X : Sheet K R I)
include X in
theorem finiteType : Algebra.FiniteType K R := Algebra.FiniteType.of_surjective _ X.onto

theorem regular [CharZero K] {n : ℕ} (e : Fin n ≃ I) : AlgebraicBundleNode.Regular (AlgebraicBundleNode.op X.frame e) := by
  obtain ⟨B,hB⟩ := AlgebraicBundleNode.residue X.chart e
  apply B.regular.image B.space.subtype
  · exact fun i v => ((AlgebraicBundleNode.op X.frame e).act_sub _ _ i v).symm
  intro v
  exact ⟨⟨v,hB (X.onto v)⟩,rfl⟩

variable {J : Type} (e : J ≃ I)
def relabel : Sheet K R J where
  frame :=
    { frame := X.frame.frame ∘ e
      x := X.frame.x ∘ e
      commute i j := X.frame.commute (e i) (e j)
      base i := X.frame.base (e i)
      dual i j := by simp [X.frame.dual,e.injective.eq_iff]
      unique U V h t := X.frame.unique U V h (fun i => by simpa using t (e.symm i)) }
  A := X.A
  chart :=
    { z := X.chart.z
      q := X.chart.q
      unit := X.chart.unit
      label := e.toEmbedding.trans X.chart.label
      value i := X.chart.value (e i)
      zero i hi := X.chart.zero i (fun ⟨j,hj⟩ => hi ⟨e.symm j,by simpa using hj⟩) }
  onto := X.onto
  solutions z h := by
    refine X.solutions z fun i hi => h i ?_
    rintro ⟨j,hj⟩
    exact hi ⟨e j,hj⟩

end Sheet

end SharpPeriods.AlgebraicBundleLine


end

/-! ## Ordinary smooth polynomial presentations are sheets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleResidue MvPolynomial
namespace Sheet
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem eqDet {W A : Type} [CommRing A] {d e : DecidableEq W} {f g : Fintype W}
    (M : Matrix W W A) (h : IsUnit (@Matrix.det W d f A _ M)) : IsUnit (@Matrix.det W e g A _ M) := by
  rw [Subsingleton.elim e d,Subsingleton.elim g f]
  exact h


def ofSmooth (P : Spread.Smooth K R) (o : P.logarithmic = ∅) : Sheet K R P.Index where
  frame := Coframe.relative P o
  A := Fin P.patch.m
  chart :=
    { z := P.toLocal.coord
      q := P.patch.chart
      unit := by
        have he : jacobian P.toLocal.coord P.patch.chart = Arithmetic.jacobian P.patch.poly P.patch.chart := by
          ext i j
          exact Expansion.coord P _
        rw [he]
        exact eqDet _ P.patch.unit
      label := ⟨Subtype.val,Subtype.val_injective⟩
      value i := Expansion.coord P _
      zero i h := (Expansion.coord P _).trans (P.equation (by by_contra hi; exact h ⟨⟨i,hi⟩,rfl⟩)) }
  onto x := by
    obtain ⟨p,hp⟩ := P.onto x
    exact ⟨p,(Expansion.coord P p).trans hp⟩
  solutions z h := by
    let f : MvPolynomial (Fin P.patch.m) K →ₐ[K] R := { P.patch.poly with commutes' := P.scalar }
    let g : MvPolynomial (Fin P.patch.m) K →ₐ[K] K := aeval z
    have hh : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
      change RingHom.ker P.patch.poly ≤ _
      rw [P.equations.kernel,Ideal.span_le]
      rintro _ ⟨i,hi,rfl⟩
      refine h i ?_
      rintro ⟨j,rfl⟩
      exact j.property hi
    refine ⟨f.liftOfSurjective P.onto g hh,funext fun i => ?_⟩
    change f.liftOfSurjective P.onto g hh (f (X i)) = z i
    rw [AlgHom.liftOfSurjective_apply]
    exact aeval_X _ _

end Sheet

end SharpPeriods.AlgebraicBundleLine


end

/-! ## Slicing by a coordinate -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleResidue MvPolynomial
namespace Sheet
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R]
    (X : Sheet K R (Option I)) (a : K)
def t : R := X.frame.x none
def param := X.t - algebraMap K R a
abbrev ideal := Ideal.span {X.param a}
abbrev Fiber := R ⧸ X.ideal a
def cut : R →ₐ[K] X.Fiber a := Ideal.Quotient.mkₐ K _
theorem cut_onto : Surjective (X.cut a) := Ideal.Quotient.mkₐ_surjective K _
theorem cut_zero {x : R} : X.cut a x = 0 ↔ X.param a ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem cut_param : X.cut a (X.param a) = 0 := (X.cut_zero a).mpr (dvd_refl _)

theorem cut_t : X.cut a X.t = algebraMap K _ a := by
  simpa only [param,map_sub,AlgHom.commutes,sub_eq_zero] using X.cut_param a

theorem vertical (i : I) : (X.frame.frame (some i)).op (X.param a) = 0 := by
  simp [param,t,X.frame.dual,X.frame.base]

theorem horizontal : (X.frame.frame none).op (X.param a) = 1 := by
  simp [param,t,X.frame.dual,X.frame.base]

theorem keeps (i : I) (x) (h : X.cut a x = 0) : X.cut a (X.frame.component (some i) x) = 0 := by
  obtain ⟨y,rfl⟩ := (X.cut_zero a).mp h
  change X.cut a ((X.frame.frame (some i)).op _) = 0
  rw [(X.frame.frame _).product,X.vertical,zero_mul,zero_add,map_mul,X.cut_param,zero_mul]

def descent (i : I) := Derivation.liftOfSurjective (X.cut_onto a) (X.keeps a i)
def tangent (i : I) : SharpPeriods.Lattice.RingDerivative (X.Fiber a) where
  op := (X.descent a i).toLinearMap.toAddMonoidHom
  product x y := by
    change X.descent a i (x*y) = X.descent a i x*y+x*X.descent a i y
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,add_comm]

theorem tangent_apply (i : I) (x) : (X.tangent a i).op (X.cut a x) = X.cut a ((X.frame.frame (some i)).op x) :=
  Derivation.liftOfSurjective_apply (X.cut_onto a) (X.keeps a i) x

def slice : Coframe.Coordinates K (X.Fiber a) I :=
  Coordinates.construct (X.tangent a) (fun i => X.cut a (X.frame.x (some i)))
    (by intro i b; rw [← (X.cut a).commutes,X.tangent_apply,X.frame.base,map_zero])
    (by intro i j; by_cases h : i = j <;> simp [X.tangent_apply,X.frame.dual,h])
    (by
      intro S _ g U hb hy c
      obtain ⟨x,rfl⟩ := X.cut_onto a c
      let V : Spread.Cross (g.comp (X.cut a).toRingHom) :=
        ⟨U.op.comp (X.cut a).toRingHom.toAddMonoidHom, by
          intro x y
          change U.op (X.cut a (x*y)) = _
          rw [map_mul,U.product]; rfl⟩
      let N : Spread.Cross (g.comp (X.cut a).toRingHom) := ⟨0,by simp⟩
      refine X.frame.unique V N (fun b => ?_) (fun i => ?_) x
      · change U.op (X.cut a (algebraMap K R b)) = 0
        rw [AlgHom.commutes,hb]
      cases i with
      | none => change U.op (X.cut a X.t) = 0; rw [X.cut_t,hb]
      | some i => exact hy i)

def shift (i : X.A) := X.chart.q i - C (if i = X.chart.label none then a else 0)
def rest : I ↪ X.A := ⟨fun i => X.chart.label (some i),fun _ _ h => Option.some.inj (X.chart.label.injective h)⟩

def sliceChart : Chart (X.slice a) X.A where
  z := fun i => X.cut a (X.chart.z i)
  q := X.shift a
  unit := by
    have h : jacobian (fun i => X.cut a (X.chart.z i)) (X.shift a) =
        (X.cut a).toRingHom.mapMatrix (jacobian X.chart.z X.chart.q) := by
      ext i j
      change aeval _ (pderiv j (X.shift a i)) = X.cut a (aeval _ _)
      rw [comp_aeval_apply,shift,map_sub,pderiv_C,sub_zero]
    rw [h,← RingHom.map_det]
    exact X.chart.unit.map _
  label := X.rest
  value i := by
    have ne := X.chart.label.injective.ne (Option.some_ne_none i)
    change aeval _ (X.shift a (X.chart.label (some i))) = X.cut a (X.frame.x _)
    rw [shift,ite_eq_right ne,map_zero,sub_zero,← comp_aeval_apply,X.chart.value]
  zero i hi := by
    rw [shift,map_sub,aeval_C,← comp_aeval_apply]
    by_cases e : i = X.chart.label none
    · rw [ite_eq_left e,e,X.chart.value,← t,X.cut_t,sub_self]
    rw [ite_eq_right e,X.chart.zero i (by rintro ⟨(_|i),h⟩; exact e h.symm; exact hi ⟨i,h⟩),map_zero,map_zero,sub_self]

def fiber : Sheet K (X.Fiber a) I where
  frame := X.slice a
  A := X.A
  chart := X.sliceChart a
  onto v := by
    obtain ⟨b,rfl⟩ := X.cut_onto a v
    obtain ⟨p,rfl⟩ := X.onto b
    exact ⟨p,(comp_aeval_apply _ _ _).symm⟩
  solutions z h := by
    change ∀ i ∉ range X.rest, eval z (X.shift a i) = 0 at h
    obtain ⟨f,hf⟩ := X.solutions z (by
      intro i hi
      have hn : i ≠ X.chart.label none := fun e => hi ⟨_,e.symm⟩
      simpa only [shift,ite_eq_right hn,map_zero,sub_zero] using h i (by rintro ⟨k,hk⟩; exact hi ⟨_,hk⟩))
    have ht := h (X.chart.label none) (by
      rintro ⟨i,hi⟩
      exact Option.some_ne_none _ (X.chart.label.injective hi))
    have eq : f (X.param a) = 0 := by
      rw [param,t,← X.chart.value,map_sub,f.commutes,comp_aeval_apply]
      change MvPolynomial.eval (f ∘ X.chart.z) (X.chart.q (X.chart.label none)) - a = 0
      rw [hf]
      simpa only [shift,↓reduceIte,map_sub,eval_C] using ht
    refine ⟨Ideal.Quotient.liftₐ _ f (fun b hb => ?_),hf⟩
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [map_mul,eq,zero_mul]

end Sheet

end SharpPeriods.AlgebraicBundleLine
