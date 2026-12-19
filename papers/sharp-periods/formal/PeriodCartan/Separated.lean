module

public import PeriodCartan.Pullback

@[expose] public section

/-!
# Contractions in the overlap terms
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Horizontal and vertical components of an absolute form
-/

section Restrict

open SharpPeriods.Lattice

variable {H I R : Type*} [CommRing R]

def vertical : Form (H⊕I) R →ₗ[R] Form I R where
  toFun w v := w (v.map Sum.inr)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def first (i : H) : Form (H⊕I) R →ₗ[R] Form I R := vertical.comp (ins (.inl i))

def second (i j : H) : Form (H⊕I) R →ₗ[R] Form I R := (first j).comp (ins (.inl i))

theorem vertical_ins (w : Form (H⊕I) R) (i : I) : vertical (ins (.inr i) w) = ins i (vertical w) := rfl

theorem vertical_act (w : Form (H⊕I) R) (d : RingDerivative R) : vertical (act d w) = act d (vertical w) := rfl

theorem Skew.vertical {w : Form (H⊕I) R} (h : Skew w) : Skew (vertical w) := by
  intro u v i j
  change w ((u ++ i::j::v).map Sum.inr) = -w ((u ++ j::i::v).map Sum.inr)
  simpa only [List.map_append,List.map_cons] using h (u.map Sum.inr) (v.map Sum.inr) (.inr i) (.inr j)

theorem Skew.first {w : Form (H⊕I) R} (h : Skew w) (i : H) : Skew (first i w) := (h.ins (.inl i)).vertical

theorem Skew.second {w : Form (H⊕I) R} (h : Skew w) (i j : H) : Skew (second i j w) := (h.ins (.inl i)).first j

def prolong (w : Form I R) : Form (H⊕I) R
  | [] => w []
  | .inl _ :: _ => 0
  | .inr i :: v => prolong (ins i w) v

theorem prolong_add (x y : Form I R) : prolong (H := H) (x+y) = prolong x + prolong y := by
  funext v
  induction v generalizing x y with
  | nil => rfl
  | cons j v ih => cases j <;> simp [prolong,map_add,ih]

theorem prolong_smul (a : R) (x : Form I R) : prolong (H := H) (a • x) = a • prolong x := by
  funext v
  induction v generalizing x with
  | nil => rfl
  | cons j v ih => cases j <;> simp [prolong,map_smul,ih]

def embed : Form I R →ₗ[R] Form (H⊕I) R where
  toFun := prolong
  map_add' := prolong_add
  map_smul' := prolong_smul

theorem Skew.embed {w : Form I R} (h : Skew w) : Skew (embed (H := H) w) := by
  intro u v i j
  induction u generalizing w with
  | nil =>
    cases i <;> cases j <;> try exact neg_zero.symm
    rename_i i j
    change Cartan.embed (Cartan.ins j (Cartan.ins i w)) v = -Cartan.embed (Cartan.ins i (Cartan.ins j w)) v
    rw [h.swap,map_neg,Pi.neg_apply]
  | cons k u ih =>
    cases k with
    | inl _ => exact neg_zero.symm
    | inr k => exact ih (h.ins k)

theorem vertical_embed (w : Form I R) : vertical (embed (H := H) w) = w := by
  funext v
  induction v generalizing w with
  | nil => rfl
  | cons i v ih => exact ih (ins i w)

theorem first_embed (i : H) (w : Form I R) : first i (embed w) = 0 := rfl

theorem second_embed (i j : H) (w : Form I R) : second i j (embed w) = 0 := rfl

end Restrict

/-!
## The exterior differential in separated coordinates
-/

section Absolute

variable {H I R : Type*} [CommRing R]

def rel (D : Frame (H⊕I) R) : Frame I R := fun j => D (.inr j)

theorem vertical_exterior (D : Frame (H⊕I) R) (w : Form (H⊕I) R) :
    vertical (exterior D w) = exterior (rel D) (vertical w) := by
  funext t
  induction t generalizing w with
  | nil => rfl
  | cons i v ih =>
    change _ - vertical (exterior D (ins (.inr i) w)) v = _ - exterior (rel D) (ins i (vertical w)) v
    rw [ih,vertical_ins]
    rfl

theorem first_exterior (D : Frame (H⊕I) R) (i : H) (w : Form (H⊕I) R) :
    first i (exterior D w) = act (D (.inl i)) (vertical w) - exterior (rel D) (first i w) := by
  simp only [first,LinearMap.comp_apply,ins_exterior,map_sub,vertical_act,vertical_exterior]

theorem second_exterior (D : Frame (H⊕I) R) (i j : H) (w : Form (H⊕I) R) :
    second i j (exterior D w) = act (D (.inl i)) (first j w) - act (D (.inl j)) (first i w) +
      exterior (rel D) (second i j w) := by
  simp only [second,LinearMap.comp_apply,ins_exterior,map_sub,first_exterior]
  change act _ (first j w) - (act _ (first i w) - _) = _
  abel

theorem vertical_switch (w : Form (H⊕I) R) : vertical (switch w) = switch (vertical w) := by
  funext t
  change (-1:R)^(t.map Sum.inr).length * _ = (-1:R)^t.length * _
  rw [List.length_map]
  rfl

theorem first_switch (i : H) (w : Form (H⊕I) R) : first i (switch w) = -switch (first i w) := by
  simp only [first,LinearMap.comp_apply,ins_switch,map_neg,vertical_switch]

theorem second_switch (i j : H) (w : Form (H⊕I) R) : second i j (switch w) = switch (second i j w) := by
  simp only [second,LinearMap.comp_apply,ins_switch,map_neg,first_switch,neg_neg]

end Absolute

/-!
## Transition matrices fixing the base coordinates
-/

section Adapted

open scoped Classical

namespace Map

variable {H I J K R S T : Type*} [Fintype H] [Fintype I] [CommRing R] [CommRing S] [CommRing T]
  (P : Map (H⊕I) (H⊕J) R S)

structure Adapted : Prop where
  zero : ∀ j b, P.matrix (.inr j) (.inl b) = 0
  one : ∀ b c, P.matrix (.inl b) (.inl c) = if b=c then 1 else 0

def rel : Map I J R S := ⟨P.ring,fun j i => P.matrix (.inr j) (.inr i)⟩

omit [Fintype I] in
theorem rel_compose [Fintype J] (Q : Map (H⊕J) (H⊕K) S T) (h : Q.Adapted) :
    (Q.compose P).rel = Q.rel.compose P.rel := by
  unfold rel compose
  congr 1
  funext k i
  simp only [Fintype.sum_sum_type,h.zero,zero_mul,Finset.sum_const_zero,zero_add]

variable {P} (h : P.Adapted)

include h in
theorem Adapted.closed {D : Frame (H⊕I) R} {F : Frame (H⊕J) S} (g : P.Closed D F) :
    P.rel.Closed (Cartan.rel D) (Cartan.rel F) where
  chain j a := by
    change (F (.inr j)).op (P.ring a) = _
    rw [g.chain,Fintype.sum_sum_type]
    simp only [h.zero,zero_mul,Finset.sum_const_zero,zero_add]
    rfl
  curl j k i := g.curl (.inr j) (.inr k) (.inr i)

include h in
theorem Adapted.vertical (w : Form (H⊕I) R) : vertical (P.pull w) = P.rel.pull (vertical w) := by
  funext t
  induction t generalizing w with
  | nil => rfl
  | cons j v ih =>
    change P.pull w (.inr j :: v.map Sum.inr) = _
    rw [pull_cons,Fintype.sum_sum_type]
    simp only [h.zero,zero_mul,Finset.sum_const_zero,zero_add,pull_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := ih (ins (.inr i) w)
    exact congrArg (P.matrix (.inr j) (.inr i) * ·) he

include h in
theorem Adapted.ins_horizontal (b : H) (w : Form (H⊕I) R) :
    ins (.inl b) (P.pull w) = P.pull (ins (.inl b) w) +
      ∑ i, P.matrix (.inl b) (.inr i) • P.pull (ins (.inr i) w) := by
  rw [ins_pull,Fintype.sum_sum_type]
  simp [h.one]

def extra (P : Map (H⊕I) (H⊕J) R S) (b : H) (v : Form I R) :=
  ∑ i, P.matrix (.inl b) (.inr i) • P.rel.pull (ins i v)

def pair (P : Map (H⊕I) (H⊕J) R S) (b c : H) (v : Form I R) :=
  ∑ i, P.matrix (.inl b) (.inr i) • P.extra c (ins i v)

include h in
theorem Adapted.first (b : H) (w : Form (H⊕I) R) :
    first b (P.pull w) = P.rel.pull (first b w) + P.extra b (Cartan.vertical w) := by
  simp only [Cartan.first,LinearMap.comp_apply,h.ins_horizontal,map_add,map_sum,map_smul,h.vertical,vertical_ins,extra]

include h in
theorem Adapted.second (b c : H) {w : Form (H⊕I) R} (hw : Skew w) :
    second b c (P.pull w) = P.rel.pull (second b c w) + P.extra c (Cartan.first b w) -
      P.extra b (Cartan.first c w) + P.pair b c (Cartan.vertical w) := by
  have hs (i : I) : Cartan.first c (ins (.inr i) w) = -ins i (Cartan.first c w) := by
    simp only [Cartan.first,LinearMap.comp_apply,hw.swap (.inr i) (.inl c),map_neg,vertical_ins]
  simp only [Cartan.second,LinearMap.comp_apply,h.ins_horizontal,map_add,map_sum,map_smul,h.first,
    hs,map_neg,vertical_ins,smul_add,smul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  change _ + P.extra c (Cartan.first b w) + (-P.extra b (Cartan.first c w) + P.pair b c (Cartan.vertical w)) = _
  abel

end Map

end Adapted

/-!
## Contractions in the overlap terms
-/

section Correction

open scoped Classical

namespace Map

variable {H I J R S : Type*} [Fintype H] [Fintype I] [CommRing R] [CommRing S]
  {P : Map (H⊕I) (H⊕J) R S} (h : P.Adapted)

omit [Fintype H] in
theorem extra_zero (P : Map (H⊕I) (H⊕J) R S) (i : H) : P.extra i 0 = 0 := by simp [extra]

include h in
theorem Adapted.overlap (i : H) (w : Form I R) :
    Cartan.first i (P.pull (embed w)) = P.extra i w := by
  rw [h.first,first_embed,vertical_embed,map_zero,zero_add]

include h in
theorem Adapted.overlaps (i j : H) {w : Form I R} (hw : Skew w) :
    Cartan.second i j (P.pull (embed w)) = P.pair i j w := by
  rw [h.second i j hw.embed,second_embed,vertical_embed,first_embed,first_embed,map_zero,
    extra_zero,extra_zero,zero_add,sub_self,zero_add]

end Map

end Correction

end
end SharpPeriods.Cartan
