module

public import PeriodAlgebraicBundleSheet.Analytic
public import PeriodHartshorne.Reduction

@[expose] public section

/-! # Evaluating exterior words on a list of tangent directions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open Cartan SharpPeriods.Coframe
namespace Det
variable {n : ℕ} {I : Type}
theorem annul (x : I) (v : Fin n → I → ℂ) (h : ∀ i, v i x = 0) :
    ins x (stack n v) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stack,lower,h,ih (Fin.tail v) (fun i => h i.succ),zero_smul,map_zero,sub_self]

theorem orthogonal (u : Fin n → I) (v : Fin n → I → ℂ) (h : ∀ i j, v i (u j) = if i=j then 1 else 0) :
    stack n v (List.ofFn u) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change ins (u 0) (stack (n+1) v) (List.ofFn (Fin.tail u)) = 1
    rw [stack,lower,annul _ (Fin.tail v) (fun i => by simp [Fin.tail,h]),h,ite_eq_left rfl,one_smul,map_zero,sub_zero]
    exact ih _ _ fun i j => by simp [Fin.tail,h]

def rows (n : ℕ) : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ where
  toMultilinearMap := MultilinearMap.mk' (fun v => stack n v (List.ofFn id))
    (fun v i x y => congrFun (stack_add v i x y) _) (fun v i c x => congrFun (stack_smul v i c x) _)
  map_eq_zero_of_eq' v i j h k := congrFun (stack_equal v i j h k) _

theorem equal : rows n = Matrix.detRowAlternating := by
  let e := Pi.basisFun ℂ (Fin n)
  have h : rows n e = 1 := orthogonal id e (by
    intro i j; by_cases h : i=j <;> simp [e,Pi.basisFun_apply,h,eq_comm])
  rw [AlternatingMap.eq_smul_basis_det e (rows n),h,one_smul]
  exact Pi.basisFun_det

variable {J R : Type} [Fintype I] [CommRing R] (P : Cartan.Map I J R ℂ)
def grad (v : I → R) (j : J) := ∑ i, P.matrix j i * P.ring (v i)

theorem raise (v : I → R) (w : Form I R) :
    P.pull (Coframe.raise v w) = Coframe.raise (grad P v) (P.pull w) := by
  funext t
  induction t generalizing w with
  | nil => exact map_zero P.ring
  | cons j t ih =>
    change ins j (P.pull (Coframe.raise v w)) t = ins j (Coframe.raise _ _) t
    simp only [P.ins_pull,Coframe.lower,map_sub,P.pull_smul,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      ih,grad,Finset.sum_mul,map_sum,map_smul,mul_sub,Finset.sum_sub_distrib,mul_assoc]

theorem word (v : Fin n → I → R) : P.pull (stack n v) = stack n (grad P ∘ v) := by
  induction n with
  | zero => exact Coordinates.pull_unit P
  | succ n ih => rw [stack,raise,ih,stack]; rfl
end Det

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## Representing coordinate forms in smooth or algebraic function rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open Cartan SharpPeriods.Coframe
variable (K R I : Type) [Field K] [CommRing R] [Algebra K R]
/-- Directional derivatives suffice to read forms, even when the full
Kähler module of the function ring has other differentials. -/
structure Directions where
  frame : Frame I R
  x : I → R
  commute : Cartan.commute frame
  base : ∀ i a, (frame i).op (algebraMap K R a) = 0
  dual : ∀ i j, (frame i).op (x j) = if i=j then 1 else 0

variable {K R I}
namespace Directions
variable (P : Directions K R I) (n : ℕ)
def encode : DeRham.Omega K R n →ₗ[R] Form I R := (word_rule P.frame K P.base).descend

variable {n}

theorem encode_symbol (v : DeRham.Word R n) : P.encode n (DeRham.symbol K v) = word P.frame v :=
  (word_rule P.frame K P.base).on_symbol v

theorem encode_form (z : DeRham.Omega K R n) : P.encode n z ∈ Proper.forms I R n := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K z
  simp only [DeRham.project_sum,map_sum,map_smul,encode_symbol]
  exact Submodule.sum_mem _ (fun v _ => Submodule.smul_mem _ _ (word_form _ P.commute v).1)

theorem encode_wedge (a : R) (z : DeRham.Omega K R n) :
    P.encode (n+1) (DeRham.wedge K a n z) = raise (grad P.frame a) (P.encode n z) := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K z
  simp only [DeRham.project_sum,map_sum,map_smul,DeRham.wedge_apply,encode_symbol,word_cons]

theorem encode_d (z : DeRham.Omega K R n) :
    P.encode (n+1) (DeRham.d K R n z) = exterior P.frame (P.encode n z) := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K z
  simp only [DeRham.project_sum,map_sum,map_smul,DeRham.d_term,encode_symbol,word_cons]
  exact Finset.sum_congr rfl fun v _ => cons_closed _ _ (word_form _ P.commute v).2


variable [Fintype I]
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


variable [CharZero K]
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
    simp only [encode_wedge,ih (Coordinates.ins_form h _)]
    exact P.homogeneous h


end Directions

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## Tangent samples of the Kähler representation and its exterior derivative -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open Cartan AlgebraicBundleForms
namespace Directions
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R] [Fintype I]
    (P : Directions K R I) {n : ℕ} (S : DeRham.Sample K R ℂ n)

def test : Cartan.Map I (Fin n) R ℂ := ⟨S.point,fun j i => S.tangent (P.x i) j⟩
def Tangent := ∀ a, Det.grad (P.test S) (Cartan.grad P.frame a) = S.tangent a

theorem sample (h : P.Tangent S) (v : DeRham.Omega K R n) :
    S.read v = (P.test S).pull (P.encode n v) (List.ofFn id) := by
  have hw (a : DeRham.Word R n) :
      S.read (DeRham.symbol K a) = (P.test S).pull (P.encode n (DeRham.symbol K a)) (List.ofFn id) := by
    rw [S.read_symbol,P.encode_symbol,Coframe.word,Det.word]
    have he : Det.grad (P.test S) ∘ Cartan.grad P.frame ∘ a = S.tangent ∘ a := funext fun i => h _
    rw [he]
    change Matrix.detRowAlternating (S.tangent ∘ a) = Det.rows n (S.tangent ∘ a)
    rw [Det.equal]
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K v
  simp only [DeRham.project_sum,map_sum,S.read_scale,map_smul,Cartan.Map.pull_smul,hw,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  rfl

omit [Fintype I] in
theorem cut_delta (w : Form I R) (n : ℕ) : cut (n+1) (exterior P.frame w) = exterior P.frame (cut n w) := by
  funext t
  rw [cut_apply]
  split
  · rename_i ht
    rw [← sub_eq_zero,← Pi.sub_apply,← map_sub]
    exact at_degree t (fun v hv => by rw [Pi.sub_apply,cut_apply,ite_eq_left (by omega),sub_self])
  rename_i ht
  exact (at_degree _ (fun v hv => cut_mem n _ v (by omega))).symm

variable [CharZero K]
def represent (n : ℕ) (w : Alt.Space I R) := P.decode n (cut n w.val)
theorem represents (n) (w : Alt.Space I R) : P.encode n (P.represent n w) = cut n w.val :=
  P.encode_decode ⟨w.property.cut n,cut_mem _ _⟩

theorem reads (h : P.Tangent S) (w : Alt.Space I R) :
    S.read (P.represent n w) = (P.test S).pull w.val (List.ofFn id) := by
  rw [P.sample S h,represents,← Cartan.Map.cut,cut_apply,List.length_ofFn,ite_eq_left rfl]

theorem deriv (T : DeRham.Sample K R ℂ (n+1)) (h : P.Tangent T) (w : Alt.Space I R) :
    T.read (DeRham.d K R n (P.represent n w)) = (P.test T).pull (exterior P.frame w.val) (List.ofFn id) := by
  rw [P.sample T h,encode_d,represents,← cut_delta,← Cartan.Map.cut,cut_apply,List.length_ofFn,ite_eq_left rfl]
end Directions

end SharpPeriods.AlgebraicBundleStokes
