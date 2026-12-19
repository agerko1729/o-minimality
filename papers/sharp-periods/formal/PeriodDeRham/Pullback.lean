module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Algebraic differential forms on an affine ring

A word represents the wedge of the differentials
of its entries. The free module on these words
is factored by alternation and the derivation
relations in each position.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (n : ℕ)

abbrev Word := Fin n → A

abbrev Raw := Word A n →₀ A

variable {A n} in
def basic (v : Word A n) : Raw A n := Finsupp.single v 1

inductive Identity : Raw A n → Prop
  | equal (v : Word A n) (i j : Fin n) (he : v i = v j) (hne : i ≠ j) : Identity (basic v)
  | base (v : Word A n) (i : Fin n) (a : K) (h : v i = algebraMap K A a) : Identity (basic v)
  | sum (v : Word A n) (i : Fin n) (a b : A) :
      Identity (basic (update v i (a+b)) - (basic (update v i a) + basic (update v i b)))
  | mul (v : Word A n) (i : Fin n) (a b : A) :
      Identity (basic (update v i (a*b)) - (a • basic (update v i b) + b • basic (update v i a)))

def relations := Submodule.span A {z | Identity K A n z}

abbrev Omega := Raw A n ⧸ relations K A n

def project : Raw A n →ₗ[A] Omega K A n := (relations K A n).mkQ

variable {A n}

theorem project_zero {z : Raw A n} (h : Identity K A n z) : project K A n z = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span h)

def symbol (v : Word A n) : Omega K A n := project K A n (basic v)

theorem symbol_equal (v : Word A n) {i j : Fin n} (h : v i = v j) (he : i ≠ j) : symbol K v = 0 :=
  project_zero K (.equal v i j h he)

theorem symbol_base (v : Word A n) (i : Fin n) (a : K) (h : v i = algebraMap K A a) : symbol K v = 0 :=
  project_zero K (.base v i a h)

theorem symbol_sum (v : Word A n) (i : Fin n) (a b : A) :
    symbol K (update v i (a+b)) = symbol K (update v i a) + symbol K (update v i b) := by
  have h := project_zero K (.sum v i a b)
  rwa [map_sub,map_add,sub_eq_zero] at h

theorem symbol_mul (v : Word A n) (i : Fin n) (a b : A) :
    symbol K (update v i (a*b)) = a • symbol K (update v i b) + b • symbol K (update v i a) := by
  have h := project_zero K (.mul v i a b)
  rwa [map_sub,map_add,map_smul,map_smul,sub_eq_zero] at h

theorem raw_sum (z : Raw A n) : ∑ v ∈ z.support, z v • basic v = z := by
  simp only [basic,Finsupp.smul_single_one]
  exact z.sum_single

theorem project_sum (z : Raw A n) : project K A n z = ∑ v ∈ z.support, z v • symbol K v := by
  calc
    _ = project K A n (∑ v ∈ z.support, z v • basic v) := by rw [raw_sum]
    _ = _ := by simp only [map_sum,map_smul,symbol]

theorem symbol_surj (z : Omega K A n) : ∃ v : Raw A n, project K A n v = z :=
  (relations K A n).mkQ_surjective z

end SharpPeriods.DeRham

end

/-!
## The universal property on words

Specifying the symbols and checking the four
families of identities determines a linear map
on algebraic differential forms.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

variable (K : Type) {A V : Type} [CommRing K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module A V] {n : ℕ}

structure Rule (f : Word A n → V) : Prop where
  equal : ∀ v i j, v i = v j → i ≠ j → f v = 0
  base : ∀ v i a, v i = algebraMap K A a → f v = 0
  sum : ∀ v i a b, f (update v i (a+b)) = f (update v i a) + f (update v i b)
  mul : ∀ v i a b, f (update v i (a*b)) = a • f (update v i b) + b • f (update v i a)

theorem rule_symbol : Rule K (symbol K (A := A) (n := n)) :=
  ⟨fun v _ _ => symbol_equal K v,symbol_base K,symbol_sum K,symbol_mul K⟩

theorem ext {f g : Omega K A n →ₗ[A] V} (he : ∀ v, f (symbol K v) = g (symbol K v)) : f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := symbol_surj K z
  simp only [project_sum,map_sum,map_smul,he]

namespace Rule

variable {K} {f : Word A n → V} (h : Rule K f)

include h in
theorem null : relations K A n ≤ (Finsupp.linearCombination A f).ker := by
  refine Submodule.span_le.mpr fun z hz => ?_
  have he (v) : Finsupp.linearCombination A f (basic v) = f v := by simp [basic]
  change Finsupp.linearCombination A f z = 0
  cases hz with
  | equal v i j heq hi => rw [he,h.equal v i j heq hi]
  | base v i a hi => rw [he,h.base v i a hi]
  | sum v i a b => rw [map_sub,map_add,he,he,he,h.sum,sub_self]
  | mul v i a b => rw [map_sub,map_add,map_smul,map_smul,he,he,he,h.mul,sub_self]

def descend : Omega K A n →ₗ[A] V :=
  (relations K A n).liftQ (Finsupp.linearCombination A f) h.null

@[simp] theorem on_symbol (v : Word A n) : h.descend (symbol K v) = f v := by
  change Finsupp.linearCombination A f (basic v) = _
  simp [basic]

end Rule

theorem rule_cons (a : A) : Rule K (fun v : Word A n => symbol K (Fin.cons a v)) where
  equal v i j he hi := symbol_equal K (Fin.cons a v) (i := i.succ) (j := j.succ) (by simpa using he) (by simpa using hi)
  base v i b he := symbol_base K (Fin.cons a v) i.succ b (by simpa using he)
  sum v i b c := by simp only [Fin.cons_update,symbol_sum]
  mul v i b c := by simp only [Fin.cons_update,symbol_mul]

def wedge (a : A) (n : ℕ) := (rule_cons (n := n) K a).descend

theorem wedge_apply (a : A) (v : Word A n) : wedge K a n (symbol K v) = symbol K (Fin.cons a v) :=
  (rule_cons K a).on_symbol v

theorem cons_sum (a b : A) (v : Word A n) :
    symbol K (Fin.cons (a+b) v) = symbol K (Fin.cons a v) + symbol K (Fin.cons b v) := by
  simpa only [Fin.update_cons_zero] using symbol_sum K (Fin.cons a v) 0 a b

theorem cons_mul (a b : A) (v : Word A n) :
    symbol K (Fin.cons (a*b) v) = a • symbol K (Fin.cons b v) + b • symbol K (Fin.cons a v) := by
  simpa only [Fin.update_cons_zero] using symbol_mul K (Fin.cons a v) 0 a b

theorem cons_duplicate (i : Fin n) (a : A) (v : Word A n) :
    symbol K (Fin.cons a (update v i a)) = 0 :=
  symbol_equal K _ (i := i.succ) (j := 0) (by simp) (Fin.succ_ne_zero _)

theorem cons_cancel (i : Fin n) (a b : A) (v : Word A n) :
    symbol K (Fin.cons a (update v i b)) + symbol K (Fin.cons b (update v i a)) = 0 := by
  have h := cons_duplicate K i (a+b) v
  rw [cons_sum,(rule_cons K a).sum,(rule_cons K b).sum,cons_duplicate,cons_duplicate,zero_add,add_zero] at h
  exact h

end SharpPeriods.DeRham

end

/-!
## Exterior differentiation

On a word with coefficient c the differential
inserts the differential of c in first position.
This respects the relations and squares to zero.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (n : ℕ)

def first (v : Word A n) : A →+ Omega K A (n+1) where
  toFun a := symbol K (Fin.cons a v)
  map_zero' := symbol_base K _ 0 0 (by simp)
  map_add' a b := cons_sum K a b v

def derive : Raw A n →+ Omega K A (n+1) := Finsupp.liftAddHom (first K A n)

variable {A n}

theorem derive_term (a : A) (v : Word A n) :
    derive K A n (a • basic v) = symbol K (Fin.cons a v) := by
  change derive K A n (a • basic v) = first K A n v a
  simp [derive,basic]

theorem derive_basic (v : Word A n) : derive K A n (basic v) = 0 := by
  rw [← one_smul A (basic v),derive_term]
  exact symbol_base K _ 0 1 (by simp)

theorem derive_product (a : A) (z : Raw A n) :
    derive K A n (a • z) = a • derive K A n z + wedge K a n (project K A n z) := by
  rw [← raw_sum z]
  simp only [Finset.smul_sum,map_sum,smul_smul,derive_term,map_smul,cons_mul,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => congrArg (_ • ·) (wedge_apply K a v).symm

theorem derive_identity {z : Raw A n} (h : Identity K A n z) : derive K A n z = 0 := by
  cases h with
  | equal => exact derive_basic ..
  | base => exact derive_basic ..
  | sum => rw [map_sub,map_add,derive_basic,derive_basic,derive_basic,zero_add,sub_self]
  | mul v i a b => rw [map_sub,map_add,derive_basic,derive_term,derive_term,cons_cancel,sub_self]

theorem derive_null {z : Raw A n} (h : z ∈ relations K A n) : derive K A n z = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx => exact derive_identity K hx
  | zero => exact map_zero _
  | add x y hx hy ix iy => rw [map_add,ix,iy,add_zero]
  | smul a x hx ix =>
    have he : project K A n x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [derive_product,he,ix,map_zero,smul_zero,add_zero]

variable (A n)

def d : Omega K A n →+ Omega K A (n+1) :=
  QuotientAddGroup.lift (relations K A n).toAddSubgroup (derive K A n) (fun _ hx => derive_null K hx)

variable {A n}

theorem d_project (x : Raw A n) : d K A n (project K A n x) = derive K A n x := rfl

theorem d_term (a : A) (v : Word A n) :
    d K A n (a • symbol K v) = symbol K (Fin.cons a v) := by
  unfold symbol
  rw [← map_smul,d_project,derive_term]
  rfl

theorem d_symbol (v : Word A n) : d K A n (symbol K v) = 0 := derive_basic K v

theorem leibniz (a : A) (ω : Omega K A n) :
    d K A n (a • ω) = a • d K A n ω + wedge K a n ω := by
  obtain ⟨z,rfl⟩ := symbol_surj K ω
  rw [← map_smul,d_project,derive_product,d_project]

theorem d_squared (ω : Omega K A n) : d K A (n+1) (d K A n ω) = 0 := by
  obtain ⟨z,rfl⟩ := symbol_surj K ω
  simp only [project_sum,map_sum,d_term,d_symbol,Finset.sum_const_zero]

end SharpPeriods.DeRham

end

/-!
## Pullback of algebraic forms

A homomorphism over the base acts on all entries
of a word and on its scalar coefficient. It
commutes with exterior differentiation.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

variable {K A B C : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] (f : A →ₐ[K] B) (n : ℕ)

theorem map_update (v : Word A n) (i : Fin n) (a : A) :
    f ∘ update v i a = update (f ∘ v) i (f a) := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem map_cons (v : Word A n) (a : A) : f ∘ Fin.cons a v = Fin.cons (f a) (f ∘ v) := by
  funext j
  cases j using Fin.cases <;> simp

theorem pull_rule : letI := Module.compHom (Omega K B n) f.toRingHom
    Rule K (fun v : Word A n => symbol K (f ∘ v)) := by
  let _ := Module.compHom (Omega K B n) f.toRingHom
  refine ⟨fun v i j h he => symbol_equal K _ (congrArg f h) he,fun v i a h => ?_,fun v i a b => ?_,fun v i a b => ?_⟩
  · exact symbol_base K _ i a ((congrArg f h).trans (f.commutes a))
  · simp only [map_update,map_add,symbol_sum]
  · simp only [map_update,map_mul,symbol_mul]
    rfl

def pull : Omega K A n →+ Omega K B n :=
  letI := Module.compHom (Omega K B n) f.toRingHom
  (pull_rule f n).descend.toAddMonoidHom

theorem pull_symbol (v : Word A n) : pull f n (symbol K v) = symbol K (f ∘ v) := by
  let _ := Module.compHom (Omega K B n) f.toRingHom
  exact (pull_rule f n).on_symbol v

theorem pull_smul (a : A) (z : Omega K A n) : pull f n (a • z) = f a • pull f n z := by
  let _ := Module.compHom (Omega K B n) f.toRingHom
  exact (pull_rule f n).descend.map_smul a z

theorem pull_id (z : Omega K A n) : pull (AlgHom.id K A) n z = z := by
  obtain ⟨x,rfl⟩ := symbol_surj K z
  simp only [project_sum,map_sum,pull_smul,pull_symbol]
  rfl

theorem pull_comp (g : B →ₐ[K] C) (z : Omega K A n) : pull (g.comp f) n z = pull g n (pull f n z) := by
  obtain ⟨x,rfl⟩ := symbol_surj K z
  simp only [project_sum,map_sum,pull_smul,pull_symbol]
  rfl

theorem pull_d (z : Omega K A n) : pull f (n+1) (d K A n z) = d K B n (pull f n z) := by
  obtain ⟨x,rfl⟩ := symbol_surj K z
  simp only [project_sum,map_sum,pull_smul,pull_symbol,d_term,map_cons]

end SharpPeriods.DeRham