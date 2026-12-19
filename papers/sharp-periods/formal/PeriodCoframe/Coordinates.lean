module

public import PeriodDeRham.Exterior
public import PeriodSpread.Lifts
public import PeriodSpread.Transition

@[expose] public section

/-!
# Coordinates on a finite extension of the rational function field
-/

namespace SharpPeriods.Coframe

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A differential coframe is dual to a Kähler coordinate basis
-/

section Data

open Cartan Spread
open scoped Classical

variable (K R I : Type) [Field K] [CommRing R] [Algebra K R] [Fintype I]

/-- Derivations into any algebra are determined by the functions
in the coordinate tuple and by the constants. -/
structure Coordinates where
  frame : Frame I R
  x : I → R
  commute : Cartan.commute frame
  base : ∀ i a, (frame i).op (algebraMap K R a) = 0
  dual : ∀ i j, (frame i).op (x j) = if i=j then 1 else 0
  unique : ∀ {S : Type} [CommRing S] {g : R →+* S} (U V : Cross g),
    (∀ a, U.op (algebraMap K R a) = V.op (algebraMap K R a)) →
    (∀ i, U.op (x i) = V.op (x i)) → ∀ a, U.op a = V.op a

variable {K R I}

def relative (P : Smooth K R) (h : P.logarithmic = ∅) : Coordinates K R P.Index where
  frame := P.vertical
  x := P.x
  commute := by
    let D : SharpPeriods.Lattice.Calculus K Empty := ⟨Empty.elim,fun i => Empty.elim i⟩
    exact fun i j => P.commutes (D := D) (fun k => Empty.elim k) (.inr i) (.inr j)
  base := P.vertical_const
  dual i j := by rw [P.vertical_param]; simp [Smooth.weight,h]
  unique := P.unique

namespace Coordinates

variable (P : Coordinates K R I) {S : Type} [CommRing S] {g : R →+* S} (U : Cross g)

theorem chain (h : ∀ c, U.op (algebraMap K R c) = 0) (a : R) :
    U.op a = ∑ i, U.op (P.x i) * g ((P.frame i).op a) := by
  refine P.unique U (Cross.fromSource g (fun i => U.op (P.x i)) P.frame) (fun c => ?_) (fun j => ?_) a
  · change U.op _ = ∑ i, _ * g ((P.frame i).op (algebraMap K R c))
    simp only [h,P.base,map_zero,mul_zero,Finset.sum_const_zero]
  · change U.op _ = ∑ i, _ * g ((P.frame i).op (P.x j))
    simp [P.dual,apply_ite]

variable {M : Type} [AddCommGroup M] [Module R M] [Module K M] (D : Derivation K R M)

theorem rule (a : R) : D a = ∑ i, (P.frame i).op a • D (P.x i) := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite R).symm.toRingHom
  let _ : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  let f := TrivSqZeroExt.inlHom R M
  let t := TrivSqZeroExt.inrHom R M
  let V : Cross f :=
    { op := t.toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom
      product b c := by
        change t (D (b*c)) = TrivSqZeroExt.inr (D b) * TrivSqZeroExt.inl c + TrivSqZeroExt.inl b * TrivSqZeroExt.inr (D c)
        rw [D.leibniz,map_add,TrivSqZeroExt.inr_mul_inl,TrivSqZeroExt.inl_mul_inr,add_comm]
        rfl }
  have he := P.chain V (fun c => by change t (D _) = 0; rw [D.map_algebraMap,map_zero]) a
  have hu : t (D a) = t (∑ i, (P.frame i).op a • D (P.x i)) := by
    change t (D a) = _ at he
    rw [he,map_sum]
    exact Finset.sum_congr rfl fun i _ => TrivSqZeroExt.inr_mul_inl _ _
  exact congrArg TrivSqZeroExt.snd hu

theorem expand (a : R) : KaehlerDifferential.D K R a = ∑ i, (P.frame i).op a • KaehlerDifferential.D K R (P.x i) :=
  P.rule _ _

end Coordinates

end Data

/-!
## Components of a Kähler differential
-/

section Basis

open Cartan DeRham
open scoped Classical

namespace Coordinates

variable {K R I : Type} [Field K] [CommRing R] [Algebra K R] [Fintype I] (P : Coordinates K R I)

def component (i : I) : Derivation K R R :=
  Derivation.mk'
    { toFun := (P.frame i).op
      map_add' := map_add _
      map_smul' := fun a b => by
        rw [Algebra.smul_def,(P.frame i).product,P.base,zero_mul,zero_add,Algebra.smul_def]
        rfl }
    (fun a b => by change (P.frame i).op (a*b) = a * (P.frame i).op b + b * (P.frame i).op a
                   rw [(P.frame i).product,mul_comm b,add_comm])

def repr : One K R →ₗ[R] (I → R) := LinearMap.pi fun i => (P.component i).liftKaehlerDifferential

omit [Fintype I] in
theorem repr_d (a : R) : P.repr (KaehlerDifferential.D K R a) = grad P.frame a :=
  funext fun i => (P.component i).liftKaehlerDifferential_comp_D a

def linear : (I → R) →ₗ[R] One K R where
  toFun v := ∑ i, v i • KaehlerDifferential.D K R (P.x i)
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem repr_linear (v : I → R) : P.repr (P.linear v) = v := by
  change P.repr (∑ i, v i • KaehlerDifferential.D K R (P.x i)) = v
  rw [map_sum]
  funext i
  simp [Finset.sum_apply,repr_d,grad,P.dual]

theorem linear_repr (w : One K R) : P.linear (P.repr w) = w := by
  refine one_induction (P := fun w => P.linear (P.repr w) = w) ?_ ?_ ?_ ?_ w
  · intro a; rw [repr_d]; exact (P.expand a).symm
  · simp
  · intro a b ha hb; rw [map_add,map_add,ha,hb]
  · intro c a ha; rw [map_smul,map_smul,ha]

def basis : One K R ≃ₗ[R] (I → R) :=
  LinearEquiv.ofLinearMap P.repr P.linear
    (LinearMap.ext P.repr_linear) (LinearMap.ext P.linear_repr)

end Coordinates

end Basis

/-!
## Absolute coordinates from an ordinary smooth presentation over a differential field
-/

section Compose

open Cartan Spread SharpPeriods.Lattice
open scoped Classical

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] {g : B →+* S}

def restrict (U : Cross g) (f : A →+* B) : Cross (g.comp f) where
  op := U.op.comp f.toAddMonoidHom
  product a b := by change U.op (f (a*b)) = _; rw [map_mul,U.product]; rfl

namespace Coordinates

variable {K L R H : Type} [Field K] [Field L] [Algebra K L] [Fintype H] (Q : Coordinates K L H)
  [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R] (P : Smooth L R)

def calculus : Calculus L H := ⟨fun i => (Q.frame i).op,fun i => (Q.frame i).product⟩

omit [Fintype H] in
theorem commuting : Commuting Q.calculus := Q.commute

def absolute (h : P.logarithmic = ∅) : Coordinates K R (H⊕P.Index) where
  frame := P.frame Q.calculus
  x := Sum.elim (fun i => algebraMap L R (Q.x i)) P.x
  commute := P.commutes Q.commuting
  base i a := by
    rw [IsScalarTower.algebraMap_apply K L R]
    cases i with
    | inl j => rw [P.frame_lift]; exact (congrArg (algebraMap L R) (Q.base j a)).trans (map_zero _)
    | inr j => exact P.frame_const _ _ _
  dual i j := by
    cases j with
    | inr j => simp [P.frame_x,Smooth.weight,h]
    | inl j =>
      cases i with
      | inr i => simp [P.frame_const]
      | inl i =>
        change (P.frame _ (.inl i)).op (algebraMap L R (Q.x j)) = _
        rw [P.frame_lift]
        change algebraMap L R ((Q.frame i).op (Q.x j)) = _
        by_cases e : i=j <;> simp [Q.dual,e]
  unique U V hc hx := by
    refine P.unique U V ?_ (fun i => hx (.inr i))
    refine Q.unique (restrict U (algebraMap L R)) (restrict V (algebraMap L R)) ?_ (fun i => hx (.inl i))
    intro a
    change U.op (algebraMap L R (algebraMap K L a)) = V.op (algebraMap L R (algebraMap K L a))
    rw [← IsScalarTower.algebraMap_apply,hc]

end Coordinates

end Compose

/-!
## Coordinates on a finite extension of the rational function field
-/

section Finite

open Cartan Spread SharpPeriods.Lattice Descent Horizontal.Principal Boxes
open scoped Classical

variable {K L S : Type} [Field K] [Field L] [Algebra K L] [CommRing S] {f : L →+* S}
  (U : Cross f) (h : ∀ a, U.op (algebraMap K L a) = 0)

include h in
theorem polynomial_rule (x : L) (p : Polynomial K) :
    U.op (Polynomial.aeval x p) = f (Polynomial.aeval x p.derivative) * U.op x := by
  induction p using Polynomial.induction_on with
  | C c => simp [h]
  | add a b ha hb => simp only [map_add,ha,hb,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,map_mul,U.product,ih]
    simp only [map_add,map_mul,Polynomial.aeval_X]
    ring

include h in
theorem separable {x : L} (hx : IsSeparable K x) : U.op x = 0 := by
  have he := polynomial_rule U h x (minpoly K x)
  rw [minpoly.aeval,map_zero] at he
  have hv := Polynomial.Separable.aeval_derivative_ne_zero hx (minpoly.aeval K x)
  exact ((isUnit_iff_ne_zero.mpr hv).map f).mul_right_eq_zero.mp he.symm

variable {n d : ℕ} [Algebra (FunctionField n) L] [Algebra ℂ L]
  (E : Descent.Basis (FunctionField n) L d)
  (he : ∀ c, algebraMap ℂ L c = algebraMap (FunctionField n) L (coefficients c))

include E he in
theorem generic_zero (hc : ∀ c, U.op (algebraMap ℂ L c) = 0)
    (hx : ∀ i : Fin n, U.op (algebraMap (FunctionField n) L (Nil.pos i)) = 0) (a : L) : U.op a = 0 := by
  let : Module.Finite (FunctionField n) L := E.symm.finiteDimensional
  let g := algebraMap (FunctionField n) L
  have hp (p : CPoly n) : U.op (g (polyMap n p)) = 0 := by
    refine (U.chain (g.comp (polyMap n)) (fun c => ?_) p).trans ?_
    · exact (congrArg U.op (he c).symm).trans (hc c)
    · exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hx i)
  refine separable U (fun z => ?_) (Algebra.IsSeparable.isSeparable (FunctionField n) a)
  change U.op (g z) = 0
  obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective (CPoly n) z
  rw [map_div₀]
  change U.op (g (polyMap n b) / g (polyMap n c)) = 0
  by_cases e : g (polyMap n c) = 0
  · rw [e,div_zero,map_zero]
  have hz := congrArg U.op (mul_div_cancel₀ (g (polyMap n b)) e)
  rw [U.product,hp,hp,zero_mul,zero_add] at hz
  exact ((isUnit_iff_ne_zero.mpr e).map f).mul_right_eq_zero.mp hz

variable {D : Calculus L (Fin n)} (hd : Extends D ordinary)

def finite : Coordinates ℂ L (Fin n) where
  frame i := ⟨D.diff i,D.product i⟩
  x i := algebraMap (FunctionField n) L (Nil.pos i)
  commute := commute_base E hd
  base i a := by
    change D.diff i _ = 0
    rw [he,hd]
    simp
  dual i j := by
    change D.diff i _ = _
    rw [hd]
    by_cases h : i=j <;> simp [h]
  unique U V hc hx a := sub_eq_zero.mp
    (generic_zero (U.diff V) E he (fun c => sub_eq_zero.mpr (hc c)) (fun i => sub_eq_zero.mpr (hx i)) a)

theorem finite_calculus : (finite E he hd).calculus = D := rfl

end Finite

end
end SharpPeriods.Coframe
