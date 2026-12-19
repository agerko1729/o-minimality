module

public import PeriodCartan.Forms

@[expose] public section

/-!
# Exterior differentiation commutes with pullback
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Pullback of alternating differential forms by a change of coframe
-/

section Move

open SharpPeriods.Lattice

variable {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]

/-- Each row gives a target tangent vector evaluated on the
source coframe. -/
structure Map (I J R S : Type*) [CommRing R] [CommRing S] where
  ring : R →+* S
  matrix : J → I → S

namespace Map

variable (P : Map I J R S)

def transform (w : Form I R) : Form J S
  | [] => P.ring (w [])
  | j::v => ∑ i, P.matrix j i * transform (ins i w) v

theorem transform_add (w t : Form I R) : P.transform (w+t) = P.transform w + P.transform t := by
  funext v
  induction v generalizing w t with
  | nil => exact map_add _ _ _
  | cons j v ih => simp only [transform,map_add,ih,Pi.add_apply,mul_add,Finset.sum_add_distrib]

def pull : Form I R →+ Form J S := AddMonoidHom.mk' P.transform P.transform_add

theorem pull_nil (w : Form I R) : P.pull w [] = P.ring (w []) := rfl

theorem pull_cons (w : Form I R) (j : J) (v : List J) :
    P.pull w (j::v) = ∑ i, P.matrix j i * P.pull (ins i w) v := rfl

theorem ins_pull (w : Form I R) (j : J) : ins j (P.pull w) = ∑ i, P.matrix j i • P.pull (ins i w) := by
  funext v; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem pull_smul (a : R) (w : Form I R) : P.pull (a • w) = P.ring a • P.pull w := by
  funext v
  induction v generalizing w with
  | nil => simp only [pull_nil,Pi.smul_apply,smul_eq_mul,map_mul]
  | cons j v ih => simp only [pull_cons,map_smul,ih,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem degree (w : Form I R) (u : List J) (h : ∀ t, t.length = u.length → w t = 0) : P.pull w u = 0 := by
  induction u generalizing w with
  | nil => rw [pull_nil,h [] rfl,map_zero]
  | cons j v ih =>
    rw [pull_cons]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (ih _ ?_)
    exact fun t ht => h (i::t) (by simp only [List.length_cons,ht])

theorem skew {w : Form I R} (h : Skew w) : Skew (P.pull w) := by
  intro u v i j
  induction u generalizing w with
  | nil =>
    simp only [List.nil_append,pull_cons,Finset.mul_sum]
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h.swap b a,map_neg,Pi.neg_apply]
    ring
  | cons t u ih =>
    rw [List.cons_append,List.cons_append,pull_cons,pull_cons,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [ih (h.ins k),mul_neg]

theorem sign (w : Form I R) : P.pull (switch w) = switch (P.pull w) := by
  funext v
  induction v generalizing w with
  | nil => simp [switch,pull_nil]
  | cons i v ih =>
    simp only [pull_cons,ins_switch,map_neg,Pi.neg_apply,ih]
    simp only [switch,List.length_cons,pow_succ,pull_cons,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Map

end Move

/-!
## Functoriality of pullback on relative and absolute forms
-/

section Comp

open SharpPeriods.Lattice

namespace Map

variable {I J K R S T : Type*} [Fintype I] [Fintype J] [CommRing R] [CommRing S] [CommRing T]
  (Q : Map J K S T) (P : Map I J R S)

def compose : Map I K R T where
  ring := Q.ring.comp P.ring
  matrix k i := ∑ j, Q.matrix k j * Q.ring (P.matrix j i)

theorem composition (w : Form I R) : Q.pull (P.pull w) = (Q.compose P).pull w := by
  funext u
  induction u generalizing w with
  | nil => rfl
  | cons k u ih =>
    simp only [pull_cons,P.ins_pull,map_sum,Q.pull_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ih]
    simp only [compose,Finset.mul_sum,Finset.sum_mul,← mul_assoc]
    rw [Finset.sum_comm]

def identity (I R : Type*) [DecidableEq I] [CommRing R] : Map I I R R :=
  ⟨RingHom.id R,fun i j => if i=j then 1 else 0⟩

theorem identity_pull [DecidableEq I] (w : Form I R) : (identity I R).pull w = w := by
  funext u
  induction u generalizing w with
  | nil => rfl
  | cons i u ih => simp only [pull_cons,ih]; simp [identity,ins]

end Map

end Comp

/-!
## Chain rule for a varying closed coframe
-/

section Transform

open SharpPeriods.Lattice

variable {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]

theorem ins_wedge (i : J) (u : J → S) (w : Form J S) :
    ins i (wedgeMap u w) = u i • w - wedgeMap u (ins i w) := rfl

theorem act_smul (d : RingDerivative S) (a : S) (w : Form J S) :
    act d (a • w) = d.op a • w + a • act d w := funext fun t => d.product a (w t)

namespace Map

variable (P : Map I J R S) (D : Frame I R) (F : Frame J S)

/-- Compatibility with the differentials of functions and
closedness of the pullbacks of the coordinate one-forms. -/
structure Closed : Prop where
  chain : ∀ j a, (F j).op (P.ring a) = ∑ i, P.matrix j i * P.ring ((D i).op a)
  curl : ∀ j k i, (F j).op (P.matrix k i) = (F k).op (P.matrix j i)

def factors (j : J) (w : Form I R) := ∑ i, P.matrix j i • P.pull (act (D i) w)

def variation (j : J) (w : Form I R) := ∑ i, wedgeMap (grad F (P.matrix j i)) (P.pull (ins i w))

theorem ins_factors (j k : J) (w : Form I R) :
    ins k (P.factors D j w) = ∑ b, P.matrix k b • P.factors D j (ins b w) := by
  simp only [factors,map_sum,map_smul,ins_pull,← act_ins,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem ins_variation (j k : J) {w : Form I R} (hw : Skew w) :
    ins k (P.variation F j w) = (∑ i, (F k).op (P.matrix j i) • P.pull (ins i w)) +
      ∑ b, P.matrix k b • P.variation F j (ins b w) := by
  simp only [variation,map_sum,ins_wedge,ins_pull,grad,Finset.sum_sub_distrib,Finset.smul_sum,map_smul]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hw.swap i b,map_neg,map_neg,smul_neg,neg_neg]

variable {P D F} (h : P.Closed D F)

include h in
theorem Closed.action (j : J) {w : Form I R} (hw : Skew w) :
    act (F j) (P.pull w) = P.factors D j w + P.variation F j w := by
  funext t
  induction t generalizing w with
  | nil =>
    have hz : P.variation F j w [] = 0 := by simp [variation,Finset.sum_apply,wedgeMap,wedge]
    simp only [Pi.add_apply,hz,add_zero,factors,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pull_nil]
    exact h.chain j (w [])
  | cons k t ih =>
    change ins k (act (F j) (P.pull w)) t = ins k (P.factors D j w + P.variation F j w) t
    rw [← act_ins,ins_pull,map_sum,map_add,ins_factors,P.ins_variation F j k hw]
    simp only [act_smul,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,ih (hw.ins _),h.curl j k,
      smul_add,Finset.sum_add_distrib]
    abel

end Map

end Transform

/-!
## Exterior differentiation commutes with pullback
-/

section Naturality

open SharpPeriods.Lattice

namespace Map

variable {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]
  {P : Map I J R S} {D : Frame I R} {F : Frame J S} (h : P.Closed D F)

include h in
theorem Closed.exterior {w : Form I R} (hw : Skew w) : exterior F (P.pull w) = P.pull (exterior D w) := by
  funext t
  induction t generalizing w with
  | nil => simp [pull_nil]
  | cons j t ih =>
    change ins j (Cartan.exterior F (P.pull w)) t = ins j (P.pull (Cartan.exterior D w)) t
    rw [ins_exterior,h.action _ hw,ins_pull,ins_pull]
    simp only [map_sum,exterior_smul,Finset.sum_add_distrib,factors,variation,ins_exterior,map_sub,
      smul_sub,Finset.sum_sub_distrib,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,ih (hw.ins _)]
    abel

end Map

end Naturality

end
end SharpPeriods.Cartan
