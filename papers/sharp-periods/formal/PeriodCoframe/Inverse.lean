module

public import PeriodCoframe.Exterior

@[expose] public section

/-!
# The algebraic de Rham complex in an ordinary coframe
-/

namespace SharpPeriods.Coframe

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Contractions recover algebraic differentials in characteristic zero
-/

section Decode

open Cartan
open scoped Classical

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

def inverseNat (n : ℕ) : R := algebraMap K R (n:K)⁻¹

variable [CharZero K]

theorem nat_inverse (n : ℕ) (hn : n ≠ 0) : (n:R) * inverseNat K R n = 1 := by
  rw [inverseNat,← map_natCast (algebraMap K R),← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one]

include K in
theorem cancel_nat {M : Type} [AddCommGroup M] [Module R M] {x y : M} {n : ℕ} (hn : n ≠ 0)
    (h : (n:R) • x = (n:R) • y) : x = y := by
  have he := congrArg (fun z => inverseNat K R n • z) h
  simp only [smul_smul,mul_comm (inverseNat K R n),nat_inverse _ _ _ hn,one_smul] at he
  exact he

namespace Coordinates

variable {K R} {I : Type} [Fintype I] (P : Coordinates K R I)

def constantTerm : Form I R →ₗ[R] DeRham.Omega K R 0 where
  toFun w := w [] • DeRham.symbol K Fin.elim0
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

def decode : (n : ℕ) → Form I R →ₗ[R] DeRham.Omega K R n
  | 0 => constantTerm
  | n+1 => inverseNat K R (n+1) • ∑ i, (DeRham.wedge K (P.x i) n).comp ((decode n).comp (ins i))

theorem decode_succ (n : ℕ) (w : Form I R) :
    ((n+1:ℕ):R) • P.decode (n+1) w = ∑ i, DeRham.wedge K (P.x i) n (P.decode n (ins i w)) := by
  rw [decode,LinearMap.smul_apply,smul_smul,nat_inverse K R _ (Nat.succ_ne_zero _),one_smul]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply]

omit [CharZero K] in
theorem expand_wedge (n : ℕ) (a : R) (z : DeRham.Omega K R n) :
    ∑ i, (P.frame i).op a • DeRham.wedge K (P.x i) n z = DeRham.wedge K a n z := by
  have he := congrArg (fun q => DeRham.act K R n q z) (P.expand a)
  simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,DeRham.act_d] using he.symm

theorem decode_raise (n : ℕ) (a : R) (w : Form I R) :
    P.decode (n+1) (raise (grad P.frame a) w) = DeRham.wedge K a n (P.decode n w) := by
  induction n generalizing w with
  | zero =>
    apply cancel_nat K R (Nat.succ_ne_zero 0)
    rw [decode_succ]
    simp only [lower,map_sub,map_smul,show ∀ v, P.decode 0 (raise (grad P.frame a) v) = 0 from
      fun _ => zero_smul _ _,sub_zero,grad,Nat.cast_one,one_smul]
    exact P.expand_wedge 0 a _
  | succ n ih =>
    apply cancel_nat K R (Nat.succ_ne_zero (n+1))
    rw [decode_succ]
    simp only [lower,map_sub,map_smul,ih,Finset.sum_sub_distrib,grad,expand_wedge]
    have he (i : I) := eq_neg_of_add_eq_zero_left (DeRham.basic_pair (K := K) (P.x i) a (P.decode n (ins i w)))
    simp only [he,Finset.sum_neg_distrib,sub_neg_eq_add,← map_sum,← decode_succ,map_smul]
    rw [Nat.cast_succ (n+1),add_smul,one_smul]
    exact add_comm ..

end Coordinates

end Decode

/-!
## The degree operator in a coordinate coframe
-/

section Euler

open Cartan
open scoped Classical

namespace Coordinates

variable {K R I : Type} [Field K] [CommRing R] [Algebra K R] [Fintype I] (P : Coordinates K R I)

def euler (w : Form I R) := ∑ i, raise (grad P.frame (P.x i)) (ins i w)

theorem ins_euler (j : I) {w : Form I R} (h : Skew w) : ins j (P.euler w) = ins j w + P.euler (ins j w) := by
  unfold euler
  simp only [map_sum,lower,grad,P.dual]
  have he (i : I) := h.swap i j
  simp only [he,map_neg,sub_neg_eq_add,Finset.sum_add_distrib]
  congr 1
  simp

theorem degree {w : Form I R} (h : Skew w) (v : List I) : P.euler w v = (v.length:R) * w v := by
  induction v generalizing w with
  | nil =>
    simp only [euler,Finset.sum_apply,List.length_nil,Nat.cast_zero,zero_mul]
    exact Finset.sum_eq_zero fun _ _ => rfl
  | cons j v ih =>
    change ins j (P.euler w) v = ((v.length+1:ℕ):R) * ins j w v
    rw [ins_euler _ _ h,Pi.add_apply,ih (h.ins j),Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem homogeneous {w : Form I R} {n : ℕ} (h : w ∈ Proper.forms I R n) : P.euler w = (n:R) • w := by
  funext t
  rw [degree _ h.1,Pi.smul_apply,smul_eq_mul]
  by_cases e : t.length = n
  · rw [e]
  · rw [h.2 t e,mul_zero,mul_zero]

omit [Fintype I] in
theorem ins_form {w : Form I R} {n : ℕ} (h : w ∈ Proper.forms I R (n+1)) (i : I) : ins i w ∈ Proper.forms I R n :=
  ⟨Skew.ins h.1 i,fun v hv => h.2 (i::v) (by simpa using hv)⟩

end Coordinates

end Euler

/-!
## The algebraic de Rham complex in an ordinary coframe
-/

section Inverse

open Cartan
open scoped Classical

namespace Coordinates

variable {K R I : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R] [Fintype I] (P : Coordinates K R I) {n : ℕ}

theorem decode_word (v : DeRham.Word R n) : P.decode n (word P.frame v) = DeRham.symbol K v := by
  induction n with
  | zero =>
    change (1:R) • DeRham.symbol K (Fin.elim0 : Fin 0 → R) = _
    rw [one_smul]
    exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih => rw [word_succ,decode_raise,ih,DeRham.wedge_apply,Fin.cons_self_tail]

theorem decode_encode (z : DeRham.Omega K R n) : P.decode n (P.encode n z) = z := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K z
  simp only [DeRham.project_sum,map_sum,map_smul,encode_symbol,decode_word]

theorem encode_decode {w : Form I R} (h : w ∈ Proper.forms I R n) : P.encode n (P.decode n w) = w := by
  induction n generalizing w with
  | zero =>
    change P.encode 0 (w [] • DeRham.symbol K Fin.elim0) = w
    rw [map_smul,encode_symbol]
    funext v
    cases v with
    | nil => exact mul_one _
    | cons a u => exact (mul_zero _).trans (h.2 (a::u) (by simp)).symm
  | succ n ih =>
    apply cancel_nat K R (Nat.succ_ne_zero n)
    rw [← map_smul,decode_succ,map_sum]
    simp only [encode_wedge,ih (ins_form h _)]
    exact P.homogeneous h

def forms (n : ℕ) : DeRham.Omega K R n ≃ₗ[R] Proper.Ω I R n :=
  LinearEquiv.ofLinearMap ((P.encode n).codRestrict (Proper.forms I R n) P.encode_form)
    ((P.decode n).comp (Proper.forms I R n).subtype)
    (LinearMap.ext fun w => Subtype.ext (P.encode_decode w.2)) (LinearMap.ext P.decode_encode)

theorem forms_apply (z : DeRham.Omega K R n) : (P.forms n z).val = P.encode n z := rfl

theorem injective (n : ℕ) : Function.Injective (P.encode n) := fun _ _ h => (P.forms n).injective (Subtype.ext h)

theorem derivative (z : DeRham.Omega K R n) :
    (P.forms (n+1) (DeRham.d K R n z)).val = exterior P.frame (P.forms n z).val := P.encode_d z

variable {S J : Type} [CommRing S] [Algebra K S] [Fintype J] (Q : Coordinates K S J)
  (T : Cartan.Map I J R S) (f : R →ₐ[K] S) (he : T.ring = f.toRingHom) (h : T.Closed P.frame Q.frame)

include he h in
theorem pullback (z : DeRham.Omega K R n) :
    (Q.forms n (DeRham.pull f n z)).val = T.pull (P.forms n z).val := P.encode_pull Q T f he h z

end Coordinates

end Inverse

end
end SharpPeriods.Coframe
