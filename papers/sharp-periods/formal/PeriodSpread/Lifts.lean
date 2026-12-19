module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import PeriodSpread.Coordinates

@[expose] public section

/-!
# Flatness of the local logarithmic lifts
-/

namespace SharpPeriods.Spread

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Derivations along a change of coordinate rings
-/

section Cross

open SharpPeriods.Lattice Matrix MvPolynomial

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

/-- Derivative of a function on one chart, valued in another. -/
structure Cross where
  op : A →+ B
  product : ∀ a b, op (a*b) = op a * f b + f a * op b

namespace Cross

def fromTarget (D : RingDerivative B) : Cross f where
  op := D.op.comp f.toAddMonoidHom
  product a b := by change D.op (f (a*b)) = _; rw [map_mul,D.product]; rfl

def fromSource {I : Type*} [Fintype I] (t : I → B) (D : Cartan.Frame I A) : Cross f where
  op :=
    { toFun a := ∑ i, t i * f ((D i).op a)
      map_zero' := by simp
      map_add' _ _ := by simp only [map_add,mul_add,Finset.sum_add_distrib] }
  product a b := by
    change (∑ i, t i * f ((D i).op (a*b))) =
      (∑ i, t i * f ((D i).op a)) * f b + f a * ∑ i, t i * f ((D i).op b)
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(D i).product,map_add,map_mul,map_mul]; ring

variable {f} (U V : Cross f)

def diff : Cross f where
  op := U.op - V.op
  product a b := by
    change U.op (a*b) - V.op (a*b) = (U.op a - V.op a) * f b + f a * (U.op b - V.op b)
    rw [U.product,V.product]
    ring

variable {C : Type*} [CommRing C] {m : ℕ} (g : MvPolynomial (Fin m) C →+* A)

theorem chain (h : ∀ a, U.op (g (MvPolynomial.C a)) = 0) (x : MvPolynomial (Fin m) C) :
    U.op (g x) = ∑ i, f (g (pderiv i x)) * U.op (g (X i)) := by
  induction x using MvPolynomial.induction_on with
  | C c => simp [h]
  | add p q hp hq => simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul,U.product,hp]
    simp only [pderiv_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [pderiv_X,Ne.symm hb]
      · simp

end Cross

namespace Local

variable {K R T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing T]
  (P : Local K R) {g : R →+* T}

def param (i : Fin P.patch.m) := P.patch.poly (P.patch.chart i)

theorem kills (W : Cross g) (hc : ∀ c, W.op (algebraMap K R c) = 0)
    (hq : ∀ i, W.op (P.param i) = 0) (x : R) : W.op x = 0 := by
  let V := Arithmetic.jacobian P.patch.poly P.patch.chart
  let u := fun j => W.op (P.coord j)
  have h := W.chain P.patch.poly (fun a => (congrArg W.op (P.scalar a)).trans (hc a))
  have hj : V.map g *ᵥ u = 0 := funext fun i => (h _).symm.trans (hq i)
  have he := congrArg (fun w => (V⁻¹).map g *ᵥ w) hj
  rw [mulVec_mulVec,← Matrix.map_mul,nonsing_inv_mul V P.patch.unit,Matrix.map_one _ (map_zero _) (map_one _),
    one_mulVec,mulVec_zero] at he
  obtain ⟨p,rfl⟩ := P.onto x
  rw [h]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun he i)

theorem unique (U V : Cross g) (hc : ∀ c, U.op (algebraMap K R c) = V.op (algebraMap K R c))
    (hq : ∀ i, U.op (P.param i) = V.op (P.param i)) (x : R) : U.op x = V.op x :=
  sub_eq_zero.mp (P.kills (U.diff V) (fun c => sub_eq_zero.mpr (hc c)) (fun i => sub_eq_zero.mpr (hq i)) x)

end Local

end Cross

/-!
## Differentiating polynomial coefficients along the base
-/

section Jet

open SharpPeriods.Lattice MvPolynomial

namespace Local

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  (P : Local K R) (D : RingDerivative K)

def jet : K →+* TrivSqZeroExt R R where
  toFun x := (algebraMap K R x,algebraMap K R (D.op x))
  map_one' := TrivSqZeroExt.ext (map_one _) (by change algebraMap K R (D.op 1) = 0; rw [D.one,map_zero])
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by change algebraMap K R (D.op 0) = 0; rw [map_zero,map_zero])
  map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (by
    change algebraMap K R (D.op (a+b)) = algebraMap K R (D.op a) + algebraMap K R (D.op b)
    rw [map_add,map_add])
  map_mul' a b := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change algebraMap K R (D.op (a*b)) = algebraMap K R a * algebraMap K R (D.op b) +
      algebraMap K R (D.op a) * algebraMap K R b
    rw [D.product,map_add,map_mul,map_mul,add_comm])

def plane : MvPolynomial (Fin P.patch.m) K →+* TrivSqZeroExt R R :=
  eval₂Hom (jet D) (fun j => TrivSqZeroExt.inl (P.coord j))

theorem plane_fst (x : MvPolynomial (Fin P.patch.m) K) : (P.plane D x).fst = P.patch.poly x := by
  induction x using MvPolynomial.induction_on with
  | C c => rw [plane,eval₂Hom_C,P.scalar]; rfl
  | add a b ha hb => rw [map_add,TrivSqZeroExt.fst_add,ha,hb,map_add]
  | mul_X a i ha => rw [map_mul,TrivSqZeroExt.fst_mul,ha,map_mul,plane,eval₂Hom_X']; rfl

def coefficients : Cross P.patch.poly where
  op := (TrivSqZeroExt.sndHom R R).toAddMonoidHom.comp (P.plane D).toAddMonoidHom
  product a b := by
    change (P.plane D (a*b)).snd = _
    rw [map_mul,TrivSqZeroExt.snd_mul,plane_fst,plane_fst,add_comm]
    rfl

theorem coefficients_C (a : K) : (P.coefficients D).op (C a) = algebraMap K R (D.op a) := by
  change (P.plane D (C a)).snd = _
  rw [plane,eval₂Hom_C]
  rfl

def tangent (u : Fin P.patch.m → R) : Cross P.patch.poly where
  op := AddMonoidHom.mk' (P.patch.total u) (P.patch.total_add u)
  product := P.patch.total_mul u

def horizontal : Cross P.patch.poly :=
  (P.coefficients D).diff (P.tangent (fun i => (P.coefficients D).op (P.patch.chart i)))

theorem horizontal_C (a : K) : (P.horizontal D).op (C a) = algebraMap K R (D.op a) := by
  change (P.coefficients D).op _ - P.patch.total _ (C a) = _
  rw [coefficients_C]
  simp [Gauss.Coordinates.total]

theorem horizontal_chart (i : Fin P.patch.m) : (P.horizontal D).op (P.patch.chart i) = 0 := by
  change (P.coefficients D).op _ - P.patch.total _ (P.patch.chart i) = 0
  rw [P.patch.total_chart,sub_self]

end Local

end Jet

/-!
## Horizontal lifts in a standard smooth presentation
-/

section Factor

open SharpPeriods.Lattice

namespace Cross

variable {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} (U : Cross f)

def null : Ideal A where
  carrier := {x | f x = 0 ∧ U.op x = 0}
  add_mem' ha hb := ⟨by rw [map_add,ha.1,hb.1,add_zero],by rw [map_add,ha.2,hb.2,add_zero]⟩
  zero_mem' := ⟨map_zero _,map_zero _⟩
  smul_mem' _ _ hx := ⟨by rw [smul_eq_mul,map_mul,hx.1,mul_zero],by
    rw [smul_eq_mul,U.product,hx.1,hx.2,mul_zero,mul_zero,add_zero]⟩

variable (he : Function.Surjective f) (hu : RingHom.ker f ≤ U.null)

def value (x : B) := U.op (he x).choose

include hu in
theorem value_map (x : A) : U.value he (f x) = U.op x := by
  let y := (he (f x)).choose
  have hz : f (y-x) = 0 := by rw [map_sub,(he _).choose_spec,sub_self]
  exact sub_eq_zero.mp ((map_sub U.op y x).symm.trans (hu hz).2)

def descend : RingDerivative B where
  op :=
    { toFun := U.value he
      map_zero' := by simpa only [map_zero] using U.value_map he hu 0
      map_add' a b := by
        obtain ⟨x,rfl⟩ := he a
        obtain ⟨y,rfl⟩ := he b
        rw [← map_add,U.value_map he hu,U.value_map he hu,U.value_map he hu,map_add] }
  product a b := by
    obtain ⟨x,rfl⟩ := he a
    obtain ⟨y,rfl⟩ := he b
    change U.value he _ = U.value he _ * _ + _ * U.value he _
    rw [← map_mul,U.value_map he hu,U.value_map he hu,U.value_map he hu,U.product]

theorem descend_map (x : A) : (U.descend he hu).op (f x) = U.op x := U.value_map he hu x

end Cross

namespace Local

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  (P : Local K R) (D : RingDerivative K) {s : Set (Fin P.patch.m)} (h : P.patch.Smooth s)

include h in
theorem horizontal_null : RingHom.ker P.patch.poly ≤ (P.horizontal D).null := by
  rw [h.kernel]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨show P.patch.chart i ∈ RingHom.ker P.patch.poly from h.kernel.symm ▸ Ideal.subset_span ⟨i,hi,rfl⟩,
    P.horizontal_chart D i⟩

def lift := (P.horizontal D).descend P.onto (P.horizontal_null D h)

theorem lift_const (a : K) : (P.lift D h).op (algebraMap K R a) = algebraMap K R (D.op a) := by
  rw [← P.scalar,lift,Cross.descend_map,horizontal_C]

theorem lift_param (i : Fin P.patch.m) : (P.lift D h).op (P.param i) = 0 := by
  rw [param,lift,Cross.descend_map,horizontal_chart]

end Local

end Factor

/-!
## Relative smooth charts and logarithmic tangent frames
-/

section Smooth

open SharpPeriods.Lattice
open scoped Classical

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

/-- An affine complete intersection in étale coordinates,
with a choice of local logarithmic parameters. -/
structure Smooth extends Local K R where
  slots : Set (Fin patch.m)
  equations : patch.Smooth slots
  logarithmic : Set ↥(slotsᶜ)

namespace Smooth

variable {K R} (P : Smooth K R)

abbrev Index := ↥(P.slotsᶜ)

def x (i : P.Index) := P.toLocal.param i.val

def weight (i : P.Index) := if i ∈ P.logarithmic then P.x i else 1

theorem equation {i : Fin P.patch.m} (hi : i ∈ P.slots) : P.toLocal.param i = 0 := by
  change P.patch.chart i ∈ RingHom.ker P.patch.poly
  rw [P.equations.kernel]
  exact Ideal.subset_span ⟨i,hi,rfl⟩

theorem unique {S : Type} [CommRing S] {g : R →+* S} (U V : Cross g)
    (hc : ∀ c, U.op (algebraMap K R c) = V.op (algebraMap K R c))
    (hp : ∀ i, U.op (P.x i) = V.op (P.x i)) (a : R) : U.op a = V.op a := by
  refine P.toLocal.unique U V hc (fun j => ?_) a
  by_cases he : j ∈ P.slots
  · rw [P.equation he,map_zero,map_zero]
  · exact hp ⟨j,he⟩

def vertical (i : P.Index) :=
  P.equations.derivation (u := Pi.single i.val (P.weight i)) (by
    intro k hk
    have h : k ≠ i.val := fun he => i.2 (he ▸ hk)
    simp [h])

theorem vertical_const (i : P.Index) (a : K) : (P.vertical i).op (algebraMap K R a) = 0 := by
  rw [← P.scalar,vertical,P.equations.deriv_const]

theorem vertical_param (i j : P.Index) :
    (P.vertical i).op (P.x j) = if i=j then P.weight j else 0 := by
  rw [vertical,x,Local.param,P.equations.deriv_chart,Pi.single_apply]
  by_cases e : i=j
  · subst j; simp
  · have he : j.val ≠ i.val := fun g => e (Subtype.ext g.symm)
    rw [ite_eq_right he,ite_eq_right e]

variable {H : Type} (D : Calculus K H)

def frame : Cartan.Frame (H⊕P.Index) R :=
  Sum.elim (fun i => P.toLocal.lift ⟨D.diff i,D.product i⟩ P.equations) P.vertical

theorem frame_lift (i : H) (a : K) :
    (P.frame D (.inl i)).op (algebraMap K R a) = algebraMap K R (D.diff i a) :=
  P.toLocal.lift_const _ P.equations a

theorem frame_const (i : P.Index) (a : K) : (P.frame D (.inr i)).op (algebraMap K R a) = 0 :=
  P.vertical_const i a

theorem frame_param (i : H) (j : Fin P.patch.m) : (P.frame D (.inl i)).op (P.toLocal.param j) = 0 :=
  P.toLocal.lift_param _ P.equations j

theorem frame_x (i : H⊕P.Index) (j : P.Index) :
    (P.frame D i).op (P.x j) = if i=.inr j then P.weight j else 0 := by
  cases i with
  | inl b => exact P.frame_param D b j.val
  | inr a => rw [show (P.frame D (.inr a)) = P.vertical a from rfl,P.vertical_param]; simp

theorem frame_weight (i : H⊕P.Index) (j : P.Index) (hi : i ≠ .inr j) : (P.frame D i).op (P.weight j) = 0 := by
  unfold weight
  split
  · rw [P.frame_x,ite_eq_right hi]
  · exact (P.frame D i).one

end Smooth

end Smooth

/-!
## Flatness of the local logarithmic lifts
-/

section Commute

open SharpPeriods.Lattice
open scoped Classical

variable {K H R : Type} [Field K] [CommRing R] [Algebra K R] (D : Calculus K H)

def Commuting := ∀ i j, Function.Commute (D.diff i) (D.diff j)

namespace Smooth

variable (P : Smooth K R) {D} (h : Commuting D)

include h in
theorem scalar_commute (i j : H⊕P.Index) (a : K) :
    (P.frame D i).op ((P.frame D j).op (algebraMap K R a)) =
      (P.frame D j).op ((P.frame D i).op (algebraMap K R a)) := by
  cases i <;> cases j <;> simp only [frame_lift,frame_const,map_zero]
  exact congrArg _ (h _ _ a)

theorem param_commute (i j : H⊕P.Index) (k : P.Index) :
    (P.frame D i).op ((P.frame D j).op (P.x k)) = (P.frame D j).op ((P.frame D i).op (P.x k)) := by
  by_cases hi : i = .inr k
  · by_cases hj : j = .inr k
    · rw [hi,hj]
    · rw [frame_x,ite_eq_right hj,map_zero,frame_x,ite_eq_left hi,P.frame_weight D j k hj]
  · by_cases hj : j = .inr k
    · rw [frame_x,ite_eq_left hj,P.frame_weight D i k hi,frame_x,ite_eq_right hi,map_zero]
    · simp only [frame_x,ite_eq_right hj,ite_eq_right hi,map_zero]

include h in
theorem commutes : Cartan.commute (P.frame D) := by
  intro i j a
  apply sub_eq_zero.mp
  let U := Gauss.bracket (P.frame D i) (P.frame D j)
  refine P.patch.kills (RingHom.id R) U (fun c => ?_) (fun k => ?_) a
  · rw [RingHom.id_apply,P.scalar]
    exact sub_eq_zero.mpr (P.scalar_commute h i j c)
  · change U.op (P.toLocal.param k) = 0
    by_cases hk : k ∈ P.slots
    · rw [P.equation hk,map_zero]
    · exact sub_eq_zero.mpr (P.param_commute i j ⟨k,hk⟩)

end Smooth

end Commute

end
end SharpPeriods.Spread
