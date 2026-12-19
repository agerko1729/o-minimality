module

public import PeriodCartan.Integral

@[expose] public section

/-!
# Integral homogeneous complexes
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Homogeneous pieces of the relative complex
-/

section Cut

variable {I R : Type*} [CommRing R] {w : Form I R}

theorem Skew.repeated (h : Skew w) (h₂ : IsUnit (2:R)) (i : I) (u : List I) (hi : i ∈ u) :
    w (i::u) = 0 := by
  induction u generalizing w with
  | nil => simp at hi
  | cons j v ih =>
    rcases List.mem_cons.mp hi with he | he
    · subst j
      have ho : w (i::i::v) = -w (i::i::v) := h [] v i i
      apply h₂.mul_left_cancel
      rw [mul_zero,two_mul]
      exact eq_neg_iff_add_eq_zero.mp ho
    · have hz : w (j::i::v) = 0 := ih (h.ins j) he
      exact (h [] v i j).trans (by rw [List.nil_append,hz,neg_zero])

theorem Skew.distinct (h : Skew w) (h₂ : IsUnit (2:R)) (u : List I) (hu : w u ≠ 0) : u.Nodup := by
  induction u generalizing w with
  | nil => simp
  | cons i v ih =>
    exact List.nodup_cons.mpr ⟨fun hi => hu (h.repeated h₂ i v hi), ih (h.ins i) hu⟩

theorem Skew.vanish [Fintype I] (h : Skew w) (h₂ : IsUnit (2:R)) (u : List I) (hu : Fintype.card I < u.length) :
    w u = 0 := by
  by_contra hn
  exact (h.distinct h₂ u hn).length_le_card.not_gt hu

theorem unit_two (K R : Type*) [Field K] [CharZero K] [CommRing R] [Algebra K R] : IsUnit (2:R) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:K) ≠ 0)).map (algebraMap K R)

def cut (k : ℕ) : Form I R →ₗ[R] Form I R where
  toFun x t := if t.length = k then x t else 0
  map_add' _ _ := by ext t; by_cases h : t.length = k <;> simp [h]
  map_smul' _ _ := by ext t; by_cases h : t.length = k <;> simp [h]

theorem cut_apply (k : ℕ) (x : Form I R) (t : List I) : cut k x t = if t.length = k then x t else 0 := rfl

def homogeneous (I R : Type*) [CommRing R] (k : ℕ) : Submodule R (Form I R) where
  carrier := {x | ∀ t : List I, t.length ≠ k → x t = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb t ht := by rw [Pi.add_apply,ha t ht,hb t ht,add_zero]
  smul_mem' _ _ h t ht := by rw [Pi.smul_apply,h t ht,smul_zero]

theorem cut_mem (k : ℕ) (x : Form I R) : cut k x ∈ homogeneous I R k :=
  fun _ ht => ite_eq_right ht

theorem cut_self {k : ℕ} (hw : w ∈ homogeneous I R k) : cut k w = w := by
  funext t
  rw [cut_apply]
  split
  · rfl
  · exact (hw _ ‹_›).symm

theorem Skew.cut (h : Skew w) (k : ℕ) : Skew (cut k w) := by
  intro u v i j
  simp only [cut_apply,List.length_append,List.length_cons,h u v i j,neg_ite,neg_zero]

theorem inside_cut {U : Subring R} (h : w ∈ inside I U) (k : ℕ) : cut k w ∈ inside I U := by
  intro t
  rw [cut_apply]
  split
  · exact h t
  · exact U.zero_mem

theorem cut_sign (k : ℕ) (x : Form I R) : cut k (signMap I R x) = (-1:ℤ)^k • cut k x := by
  funext t
  change (if t.length = k then (-1:R)^t.length * x t else 0) =
    (-1:ℤ)^k • (if t.length = k then x t else 0)
  by_cases h : t.length = k <;> simp [h,zsmul_eq_mul]

theorem Map.cut {J S : Type*} [Fintype I] [CommRing S] (P : Map I J R S) (k : ℕ) (x : Form I R) :
    cut k (P.pull x) = P.pull (cut k x) := by
  funext t
  rw [cut_apply]
  split
  · rename_i ht
    have hz : P.pull (x - Cartan.cut k x) t = 0 := P.degree _ t (fun u hu => by
      rw [Pi.sub_apply,cut_apply,ite_eq_left (hu.trans ht),sub_self])
    rwa [map_sub,Pi.sub_apply,sub_eq_zero] at hz
  · rename_i ht
    exact (P.degree _ t (fun u hu => cut_mem k x u (hu ▸ ht))).symm

end Cut

/-!
## A finite decomposition into relative form degrees
-/

section Layer

open scoped Classical

variable {K J : Type*} {I R : J → Type*} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

def layer (K : Type*) [Field K] (I R : J → Type*) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (k : ℕ) :
    Cochains I R →ₗ[K] Cochains I R where
  toFun x j := cut k (x j)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a x := by
    funext j
    change cut k ((a • x) j) = _
    rw [scalars,map_smul,scalars]
    rfl

theorem layer_at (k : ℕ) (x : Cochains I R) (j : J) (v : List (I j)) :
    layer K I R k x j v = if v.length = k then x j v else 0 := rfl

theorem layer_signs (k : ℕ) (x : Cochains I R) :
    layer K I R k (signs I R x) = (-1:ℤ)^k • layer K I R k x := funext fun _ => cut_sign _ _

def graded (K : Type*) [Field K] (I R : J → Type*) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (k : ℕ) :
    Submodule K (Cochains I R) where
  carrier := {x | ∀ j, x j ∈ homogeneous _ _ k}
  zero_mem' j := (homogeneous _ _ k).zero_mem
  add_mem' hx hy j := (homogeneous _ _ k).add_mem (hx j) (hy j)
  smul_mem' a x hx j := by rw [scalars]; exact (homogeneous _ _ k).smul_mem _ (hx j)

theorem layer_mem (k : ℕ) (x : Cochains I R) : layer K I R k x ∈ graded K I R k := fun j => cut_mem k (x j)

theorem layer_eq (k : ℕ) {x : Cochains I R} (h : x ∈ graded K I R k) : layer K I R k x = x :=
  funext fun j => cut_self (h j)

variable [Fintype J] [∀ i, Fintype (I i)] {B : Index J}

def size (I : J → Type*) [∀ i, Fintype (I i)] := (∑ i, Fintype.card (I i)) + 1

theorem card_lt (j : J) : Fintype.card (I j) < size I :=
  Nat.lt_succ_of_le (Finset.single_le_sum (s := Finset.univ) (f := fun i => Fintype.card (I i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem layers [CharZero K] {x : Cochains I R} (h : Alternates x) : ∑ k : Fin (size I), layer K I R k.val x = x := by
  funext i t
  simp only [Finset.sum_apply,layer_at]
  by_cases ht : t.length < size I
  · let j : Fin (size I) := ⟨t.length,ht⟩
    have he (a : Fin (size I)) : t.length = a.val ↔ j = a := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp_rw [he]
    simp
  · have hz := (h i).vanish (unit_two K (R i)) t ((card_lt i).trans_le (Nat.le_of_not_gt ht))
    simp [hz]

namespace Data

variable (T : Data B I R)

theorem layer_boundary (k : ℕ) (x : Cochains I R) :
    layer K I R k (T.boundary x) = T.boundary (layer K I R k x) := by
  funext j
  change cut k (∑ i, B.sign j i • T.diagram.send j i (x i)) =
    ∑ i, B.sign j i • T.diagram.send j i (cut k (x i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  unfold Diagram.send
  split
  · exact congrArg _ ((T.map _).cut k (x i))
  · simp

theorem graded_boundary (k : ℕ) {x : Cochains I R} (h : x ∈ graded K I R k) : T.boundary x ∈ graded K I R k := by
  rw [← layer_eq k h,← T.layer_boundary]
  exact layer_mem k _

theorem layer_internal (k : ℕ) (x : Cochains I R)
    (h : ∀ u < k, layer K I R u x = 0) : layer K I R k (T.internal x) = 0 := by
  funext j v
  rw [layer_at]
  split
  · rename_i e
    refine at_degree v fun t ht => ?_
    have he := congrFun (congrFun (h t.length (by omega)) j) t
    simpa only [layer_at,ite_true,Pi.zero_apply] using he
  · rfl

end Data

end Layer

/-!
## Integral homogeneous complexes
-/

section Decompose

open scoped Classical

namespace Data.Lattice

variable {K J : Type*} {I R : J → Type*} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (U : Lattice K R)

def entire (I : J → Type*) := U.space I ⊓ (alternating K I R).restrictScalars U.scalar

def block (I : J → Type*) (k : ℕ) := U.entire I ⊓ (graded K I R k).restrictScalars U.scalar

theorem layer_entire (k : ℕ) {x : Cochains I R} (hx : x ∈ U.entire I) :
    layer K I R k x ∈ U.block I k :=
  ⟨⟨fun j => inside_cut (hx.1 j) k,fun j => (hx.2 j).cut k⟩,layer_mem k x⟩

def part (k : ℕ) : U.entire I →ₗ[U.scalar] U.block I k :=
  ((layer K I R k).restrictScalars U.scalar).restrict (fun _ hx => U.layer_entire k hx)

variable [Fintype J] [∀ j, Fintype (I j)]

abbrev Piece (k : Fin (size I)) := ↥(U.block I k.val)

def unpack : U.entire I →ₗ[U.scalar] (∀ k : Fin (size I), U.Piece k) :=
  LinearMap.pi fun k => U.part k.val

def pack : (∀ k : Fin (size I), U.Piece k) →ₗ[U.scalar] U.entire I where
  toFun x := ⟨∑ k, (x k).val,(U.entire I).sum_mem fun k _ => (x k).2.1⟩
  map_add' x y := by
    apply Subtype.ext
    change ∑ i, ((x i).val + (y i).val) = _
    rw [Finset.sum_add_distrib]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    change ∑ i, a • (x i).val = _
    rw [← Finset.smul_sum]
    rfl

theorem pack_unpack [CharZero K] (x : U.entire I) : U.pack (U.unpack x) = x :=
  Subtype.ext (layers (K := K) x.2.2)

theorem layer_pack (k : Fin (size I)) (x : ∀ k : Fin (size I), U.Piece k) :
    layer K I R k.val (U.pack x).val = (x k).val := by
  change layer K I R k.val (∑ i, (x i).val) = _
  rw [map_sum,Finset.sum_eq_single k]
  · exact layer_eq k.val (x k).2.2
  · intro b _ hb
    funext i t
    rw [layer_at]
    split
    · rename_i ht
      exact (x b).2.2 i t (fun he => hb (Fin.ext (he.symm.trans ht)))
    · rfl
  · simp

theorem unpack_pack (x : ∀ k : Fin (size I), U.Piece k) : U.unpack (U.pack x) = x :=
  funext fun i => Subtype.ext (U.layer_pack i x)

end Data.Lattice

end Decompose

end
end SharpPeriods.Cartan
