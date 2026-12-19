module

public import PeriodCartan.Pullback

@[expose] public section

/-!
# Differential forms on a finite algebraic diagram
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Incidence signs and complexes of compatible restriction maps
-/

section Incidence

open scoped Classical

variable {J : Type*} [Fintype J]

/-- Incidence matrix of a finite diagram, including its Čech
signs. Restrictions are given on all comparable pairs, including
pairs not directly incident. -/
structure Index (J : Type*) [Fintype J] where
  levels : ℕ
  degree : J → Fin levels
  below : J → J → Prop
  trans : ∀ i j k, below i j → below j k → below i k
  sign : J → J → ℤ
  lower : ∀ j i, sign j i ≠ 0 → below i j ∧ (degree i).val+1 = (degree j).val
  square : ∀ k i, ∑ j, sign k j * sign j i = 0

variable (B : Index J) (V : J → Type*) [∀ j, AddCommGroup (V j)]

/-- Restriction maps on the entries of the diagram. -/
structure Diagram where
  map : ∀ {i j}, B.below i j → (V i →+ V j)
  comp : ∀ {i j k} (h : B.below i j) (g : B.below j k) x,
    map g (map h x) = map (B.trans _ _ _ h g) x

namespace Diagram

variable {B V} (P : Diagram B V)

def send (j i : J) : V i →+ V j := if h : B.below i j then P.map h else 0

def boundary : (∀ j, V j) →+ (∀ j, V j) where
  toFun x j := ∑ i, B.sign j i • P.send j i (x i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]

theorem compose (k j i : J) (x : V i) :
    B.sign k j • P.send k j (B.sign j i • P.send j i x) =
      (B.sign k j * B.sign j i) • P.send k i x := by
  by_cases a : B.sign k j = 0
  · simp [a]
  by_cases b : B.sign j i = 0
  · simp [b]
  have h := (B.lower _ _ b).1
  have g := (B.lower _ _ a).1
  rw [map_zsmul,smul_smul,send,dite_eq_left g,send,dite_eq_left h,P.comp,send,dite_eq_left (B.trans i j k h g)]

theorem square (x : ∀ j, V j) : P.boundary (P.boundary x) = 0 := by
  funext k
  change (∑ j, B.sign k j • P.send k j (∑ i, B.sign j i • P.send j i (x i))) = 0
  simp only [map_sum,Finset.smul_sum,P.compose]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,B.square,zero_smul,Finset.sum_const_zero]

theorem lower {j : J} {x : ∀ j, V j} (h : ∀ i, (B.degree i).val < (B.degree j).val → x i = 0) :
    P.boundary x j = 0 := by
  change ∑ i, B.sign j i • P.send j i (x i) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases e : B.sign j i = 0
  · rw [e,zero_smul]
  have hi := (B.lower j i e).2
  rw [h i (by omega),map_zero,smul_zero]

theorem preserves (U : ∀ i, AddSubgroup (V i)) (hu : ∀ i j (h : B.below i j), MapsTo (P.map h) (U i) (U j))
    {x : ∀ j, V j} (hx : ∀ i, x i ∈ U i) (j : J) : P.boundary x j ∈ U j := by
  refine (U j).sum_mem fun i _ => (U j).zsmul_mem ?_ _
  unfold send
  split
  · exact hu _ _ _ (hx i)
  · exact (U j).zero_mem

end Diagram

end Incidence

/-!
## Differential forms on a finite algebraic diagram
-/

section Diagram

open SharpPeriods.Lattice
open scoped Classical

variable {J : Type*} [Fintype J] (B : Index J)
  (I R : J → Type*) [∀ j, Fintype (I j)] [∀ j, CommRing (R j)]

abbrev Cochains := ∀ j, Form (I j) (R j)

structure Data where
  frame : ∀ j, Frame (I j) (R j)
  commute : ∀ j, Cartan.commute (frame j)
  map : ∀ {i j}, B.below i j → Map (I i) (I j) (R i) (R j)
  closed : ∀ {i j} (h : B.below i j), (map h).Closed (frame i) (frame j)
  comp : ∀ {i j k} (h : B.below i j) (g : B.below j k), (map g).compose (map h) = map (B.trans i j k h g)

def signs : Cochains I R →+ Cochains I R where
  toFun x j := signMap _ _ (x j)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

variable {B I R}

def Alternates (x : Cochains I R) := ∀ j, Skew (x j)

omit [Fintype J] [∀ j, Fintype (I j)] in
theorem Alternates.add {x y : Cochains I R} (hx : Alternates x) (hy : Alternates y) : Alternates (x+y) :=
  fun i => (forms _ _).add_mem (hx i) (hy i)

omit [Fintype J] [∀ j, Fintype (I j)] in
theorem Alternates.signs {x : Cochains I R} (hx : Alternates x) : Alternates (signs I R x) := fun i => (hx i).sign

namespace Data

variable (T : Data B I R)

def diagram : Diagram B (fun i => Form (I i) (R i)) where
  map h := (T.map h).pull
  comp h g x := by rw [Map.composition,T.comp]

def internal : Cochains I R →+ Cochains I R where
  toFun x j := exterior (T.frame j) (x j)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def boundary := T.diagram.boundary

def differential := T.internal + (signs I R).comp T.boundary

theorem internal_square (x : Cochains I R) : T.internal (T.internal x) = 0 :=
  funext fun i => Cartan.square (T.commute i) (x i)

theorem boundary_square (x : Cochains I R) : T.boundary (T.boundary x) = 0 := T.diagram.square x

theorem internal_sign (x : Cochains I R) : T.internal (signs I R x) = -signs I R (T.internal x) :=
  funext fun i => exterior_switch (T.frame i) (x i)

theorem boundary_sign (x : Cochains I R) : T.boundary (signs I R x) = signs I R (T.boundary x) := by
  funext i
  change ∑ j, B.sign i j • T.diagram.send i j (switch (x j)) =
    signMap _ _ (∑ j, B.sign i j • T.diagram.send i j (x j))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  unfold Diagram.send
  split
  · exact congrArg _ ((T.map _).sign _)
  · simp

theorem internal_boundary {x : Cochains I R} (h : Alternates x) :
    T.internal (T.boundary x) = T.boundary (T.internal x) := by
  funext i
  change exterior (T.frame i) (∑ j, B.sign i j • T.diagram.send i j (x j)) =
    ∑ j, B.sign i j • T.diagram.send i j (exterior (T.frame j) (x j))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  unfold Diagram.send
  split
  · exact congrArg _ ((T.closed _).exterior (h j))
  · simp

theorem differential_apply (x : Cochains I R) : T.differential x = T.internal x + signs I R (T.boundary x) := rfl

theorem square {x : Cochains I R} (h : Alternates x) : T.differential (T.differential x) = 0 := by
  simp only [differential_apply,map_add,internal_square,internal_sign,boundary_sign,boundary_square,
    internal_boundary T h,map_zero,zero_add,add_zero,add_neg_cancel]

theorem skew_internal {x : Cochains I R} (h : Alternates x) : Alternates (T.internal x) := fun i => (h i).exterior

theorem skew_boundary {x : Cochains I R} (h : Alternates x) : Alternates (T.boundary x) :=
  T.diagram.preserves (fun i => (forms (I i) (R i)).toAddSubgroup) (fun _ _ h _ hx => (T.map h).skew hx) h

theorem skew {x : Cochains I R} (h : Alternates x) : Alternates (T.differential x) :=
  (T.skew_internal h).add (T.skew_boundary h).signs

end Data

end Diagram

end
end SharpPeriods.Cartan
