module

public import PeriodCoherent.Restrictions

@[expose] public section

/-!
# Extending a local section after a projective twist
-/

namespace SharpPeriods.Sheaves

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Projective modules on the standard affine intersections
-/

section Local

open Koszul Coherent MvPolynomial
open scoped Classical

variable {ι : Type*} [LinearOrder ι]

def join (i j : Face ι) : Face ι :=
  ⟨i.val ∪ j.val,Finset.Nonempty.ne_empty ((Finset.nonempty_iff_ne_empty.mpr i.2).mono Finset.subset_union_left)⟩

theorem left (i j : Face ι) : i ≤ join i j := Finset.subset_union_left
theorem right (i j : Face ι) : j ≤ join i j := Finset.subset_union_right
theorem join_le {i j k : Face ι} (hi : i ≤ k) (hj : j ≤ k) : join i j ≤ k := Finset.union_subset hi hj

def pivot (i : Face ι) := i.val.min' (Finset.nonempty_iff_ne_empty.mpr i.2)

theorem pivot_mem (i : Face ι) : pivot i ∈ i.val := Finset.min'_mem _ _

variable (A : Type*) [CommRing A] (V : Face ι → Type*) [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)]

abbrev axis (i : Face ι) : Poly ι A := X (pivot i)

abbrev prod (i : Face ι) := mon A i.val

/-- Polynomial coordinates act by their normalized affine
values on each patch. The last two conditions express the
localization of a module, including possible torsion. -/
structure Sheaf where
  res : ∀ {i j}, i ≤ j → V i →ₗ[A] V j
  id : ∀ i (x : V i), res le_rfl x = x
  comp : ∀ {i j k} (h : i ≤ j) (g : j ≤ k) (x : V i), res g (res h x) = res (h.trans g) x
  units : ∀ i a, a ∈ i.val → Function.Bijective (fun x : V i => (X a : Poly ι A) • x)
  norm : ∀ i (x : V i), axis A i • x = x
  scale : ∀ {i j} (h : i ≤ j) (p : Poly ι A) (d : ℕ), p ∈ Coherent.forms ι A d →
    ∀ x, axis A i ^ d • res h (p • x) = p • res h x
  lift : ∀ i j (x : V (join i j)), ∃ n y, axis A i ^ (n * j.val.card) • res (left i j) y = prod A j ^ n • x
  vanish : ∀ i j (x : V i), res (left i j) x = 0 → ∃ n : ℕ, prod A j ^ n • x = 0

variable {A V}

theorem smul_pow_bijective {R M : Type*} [Monoid R] [MulAction R M] {u : R}
    (h : Function.Bijective (fun x : M => u • x)) (k : ℕ) : Function.Bijective (fun x : M => u^k • x) := by
  induction k with
  | zero => simp only [pow_zero,one_smul]; exact Function.bijective_id
  | succ k hi =>
    rw [pow_succ]
    simp only [mul_smul]
    exact hi.comp h

namespace Sheaf

variable (F : Sheaf A V)

include F in
theorem product_units (i : Face ι) (s : Finset ι) (h : s ⊆ i.val) :
    Function.Bijective (fun x : V i => mon A s • x) := by
  induction s using Finset.induction with
  | empty => simp only [mon,prodAt,Finset.prod_empty,one_smul]; exact Function.bijective_id
  | insert a s ha hi =>
    have he : mon A (insert a s) = X a * mon A s := Finset.prod_insert ha
    rw [he]
    simp only [mul_smul]
    exact (F.units i a (h (Finset.mem_insert_self ..))).comp (hi ((Finset.subset_insert ..).trans h))

include F in
theorem product_bijective {i j : Face ι} (h : i ≤ j) (k : ℕ) :
    Function.Bijective (fun x : V j => prod A i ^ k • x) :=
  smul_pow_bijective (F.product_units j i.val h) k

include F in
theorem axis_bijective {i j : Face ι} (h : i ≤ j) (k : ℕ) :
    Function.Bijective (fun x : V j => axis A i ^ k • x) :=
  smul_pow_bijective (F.units j _ (show pivot i ∈ j.val from h (pivot_mem i))) k

include F in
theorem norm_pow (i : Face ι) (k : ℕ) (x : V i) : axis A i ^ k • x = x := by
  induction k with
  | zero => rw [pow_zero,one_smul]
  | succ k ih => rw [pow_succ,mul_smul,F.norm,ih]

end Sheaf

end Local

/-!
## Local coordinates of a twisted section
-/

section Twist

open Koszul Coherent MvPolynomial

namespace Sheaf

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {V : Face ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)] (F : Sheaf A V)
  {i j l : Face ι} (h : i ≤ j) (d : ℕ)

def translate (x : V i) := axis A i ^ d • F.res h x

theorem translate_zero (x : V i) : F.translate h 0 x = F.res h x := by rw [translate,pow_zero,one_smul]

theorem translate_id (x : V i) : F.translate le_rfl d x = x := by rw [translate,F.id,F.norm_pow]

theorem translate_add (x y : V i) : F.translate h d (x+y) = F.translate h d x + F.translate h d y := by
  simp only [translate,map_add,smul_add]

theorem translate_comp (g : j ≤ l) (x : V i) :
    F.translate g d (F.translate h d x) = F.translate (h.trans g) d x := by
  simp only [translate]
  rw [F.scale g _ _ (var_forms (pivot i) d),F.comp]

theorem translate_mul {p : Poly ι A} {c : ℕ} (hc : p ∈ Coherent.forms ι A c) (x : V i) :
    F.translate h (d+c) (p • x) = p • F.translate h d x := by
  unfold translate
  rw [pow_add,mul_smul,F.scale h p c hc,smul_comm]

theorem translate_prod (u : Face ι) (n k : ℕ) (x : V i) :
    F.translate h ((n+k)*u.val.card) (prod A u ^ k • x) =
      prod A u ^ k • F.translate h (n*u.val.card) x := by
  rw [Nat.add_mul,F.translate_mul h _ (prod_forms _ _)]

theorem translate_prod_zero (u : Face ι) (k : ℕ) (x : V i) :
    F.translate h (k*u.val.card) (prod A u ^ k • x) = prod A u ^ k • F.res h x :=
  F.scale h _ _ (prod_forms _ _) _

theorem translate_eq {x y : V i} (he : F.translate h d x = F.translate h d y) :
    F.res h (x-y) = 0 := by
  rw [map_sub,sub_eq_zero]
  exact (F.axis_bijective h d).1 he

def Agrees (x : ∀ i, V i) := ∀ i j (g : i ≤ j), F.translate g d (x i) = x j

theorem agrees_zero : F.Agrees d 0 := fun _ _ _ => by simp [translate]

theorem agrees_add {x y : ∀ i, V i} (hx : F.Agrees d x) (hy : F.Agrees d y) : F.Agrees d (x+y) :=
  fun i j g => by rw [Pi.add_apply,F.translate_add,hx i j g,hy i j g,Pi.add_apply]

theorem agrees_mul {x : ∀ i, V i} (hx : F.Agrees d x) {p : Poly ι A} {c : ℕ}
    (hc : p ∈ Coherent.forms ι A c) : F.Agrees (d+c) (p • x) :=
  fun i j g => by rw [Pi.smul_apply,F.translate_mul g _ hc,hx i j g,Pi.smul_apply]

end Sheaf

end Twist

/-!
## Extending a local section after a projective twist
-/

section Extend

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Sheaf

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {V : Face ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)] (F : Sheaf A V)
  {l i : Face ι} (x : V l)

/-- An extension exponent chosen separately over one patch. -/
def Lifts (k : ℕ) (y : V i) :=
  ∀ j (h : i ≤ j) (g : l ≤ j), F.translate h (k*l.val.card) y = prod A l ^ k • F.res g x

theorem local_extend (i : Face ι) : ∃ k, ∃ y : V i, F.Lifts x k y := by
  obtain ⟨k,y,hy⟩ := F.lift i l (F.res (right i l) x)
  change F.translate (left i l) (k*l.val.card) y = _ at hy
  refine ⟨k,y,fun j h g => ?_⟩
  let t := join_le h g
  rw [← F.translate_comp (left i l) _ t,hy,F.translate_prod_zero,F.comp]

theorem advance {k : ℕ} {y : V i} (h : F.Lifts x k y) (n : ℕ) :
    F.Lifts x (k+n) (prod A l ^ n • y) := by
  intro j g f
  rw [F.translate_prod,h j g f,smul_smul,← pow_add,add_comm n]

theorem eventual_lift (i : Face ι) : ∀ᶠ k : ℕ in atTop, ∃ y : V i, F.Lifts x k y := by
  obtain ⟨a,y,hy⟩ := F.local_extend x i
  filter_upwards [eventually_ge_atTop a] with n hn
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨_,F.advance x hy u⟩

theorem overlap {k : ℕ} {y : ∀ i, V i} (hy : ∀ i, F.Lifts x k (y i)) (i j : Face ι) :
    ∀ᶠ n : ℕ in atTop, ∀ g : i ≤ j, F.translate g ((k+n)*l.val.card) (prod A l ^ n • y i) = prod A l ^ n • y j := by
  by_cases g : i ≤ j
  · let h := left j l
    let q := right j l
    have he : F.translate h (k*l.val.card) (F.translate g (k*l.val.card) (y i)) =
        F.translate h (k*l.val.card) (y j) := by
      rw [F.translate_comp,hy i _ _ q,hy j _ _ q]
    obtain ⟨m,hm⟩ := F.vanish j l _ (F.translate_eq h _ he)
    filter_upwards [eventually_ge_atTop m] with n hn _
    rw [F.translate_prod,← sub_eq_zero,← smul_sub]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm m t,pow_add,mul_smul,hm,smul_zero]
  · exact Eventually.of_forall fun _ h => (g h).elim

variable [Fintype ι]

/-- A local section extends after multiplying by a power
of the product of the coordinates defining its open set.
The proof permits non-injective localization maps. -/
theorem extend : ∃ k, ∃ z, F.Agrees (k*l.val.card) z ∧ z l = prod A l ^ k • x := by
  obtain ⟨k,hk⟩ := (eventually_all.mpr (F.eventual_lift x)).exists
  choose y hy using hk
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun i => eventually_all.mpr (F.overlap x hy i))).exists
  refine ⟨k+n,fun i => prod A l ^ n • y i,hn,?_⟩
  have he := F.advance x (hy l) n l le_rfl le_rfl
  rwa [F.translate_id,F.id] at he

theorem torsion {d : ℕ} {z : ∀ i, V i} (hz : F.Agrees d z) (hl : z l = 0) :
    ∃ n : ℕ, prod A l ^ n • z = 0 := by
  have hv (i : Face ι) : ∀ᶠ n : ℕ in atTop, prod A l ^ n • z i = 0 := by
    have ht : F.translate (left i l) d (z i) = 0 := by
      rw [hz i _ _,← hz l _ (right i l),hl,translate,map_zero,smul_zero]
    have hr : F.res (left i l) (z i) = 0 := (F.axis_bijective (left i l) d).1 (ht.trans (smul_zero _).symm)
    obtain ⟨m,hm⟩ := F.vanish i l (z i) hr
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm m t,pow_add,mul_smul,hm,smul_zero]
  obtain ⟨n,hn⟩ := (eventually_all.mpr hv).exists
  exact ⟨n,funext hn⟩

end Sheaf

end Extend

end
end SharpPeriods.Sheaves
