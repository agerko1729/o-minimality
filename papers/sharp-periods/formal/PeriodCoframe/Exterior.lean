module

public import PeriodCartan.Pullback
public import PeriodCoframe.Coordinates
public import PeriodDeRham.Exterior
public import PeriodProper.Forms

@[expose] public section

/-!
# Pullback and differential in an ordinary coframe
-/

namespace SharpPeriods.Coframe

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Exterior multiplication of coordinate forms
-/

section Raise

open Cartan Function

variable {I R : Type} [CommRing R]

theorem add_wedge (u v : I → R) (w : Form I R) : wedge (u+v) w = wedge u w + wedge v w := by
  funext t
  induction t generalizing w with
  | nil => simp [wedge]
  | cons i t ih => simp only [wedge,Pi.add_apply,ih,add_mul]; abel

theorem smul_wedge (a : R) (u : I → R) (w : Form I R) : wedge (a • u) w = a • wedge u w := by
  funext t
  induction t generalizing w with
  | nil => simp [wedge]
  | cons i t ih => simp only [wedge,Pi.smul_apply,ih,smul_eq_mul,mul_sub,mul_assoc]

def raise : (I → R) →ₗ[R] (Form I R →ₗ[R] Form I R) where
  toFun := wedgeMap
  map_add' a b := LinearMap.ext (add_wedge a b)
  map_smul' a b := LinearMap.ext (smul_wedge a b)

theorem lower (i : I) (u : I → R) (w : Form I R) : ins i (raise u w) = u i • w - raise u (ins i w) :=
  ins_wedge i u w

theorem square (u : I → R) (w : Form I R) : raise u (raise u w) = 0 := by
  funext t
  induction t generalizing w with
  | nil => rfl
  | cons i t ih =>
    change ins i (raise u (raise u w)) t = _
    rw [lower,lower,map_sub,map_smul,sub_sub_cancel,ih]
    rfl

theorem pair (u v : I → R) (w : Form I R) : raise u (raise v w) + raise v (raise u w) = 0 := by
  have he := square (u+v) w
  simp only [map_add,LinearMap.add_apply,square,zero_add,add_zero] at he
  exact (add_comm ..).trans he

def unit : Form I R
  | [] => 1
  | _::_ => 0

def stack : (n : ℕ) → (Fin n → I → R) → Form I R
  | 0, _ => unit
  | n+1, v => raise (v 0) (stack n (Fin.tail v))

variable {n : ℕ}

theorem stack_add (v : Fin n → I → R) (i : Fin n) (u w : I → R) :
    stack n (update v i (u+w)) = stack n (update v i u) + stack n (update v i w) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [stack,update_self,Fin.tail_update_zero,map_add,LinearMap.add_apply]
    | succ i => simp only [stack,update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,ih,map_add]

theorem stack_smul (v : Fin n → I → R) (i : Fin n) (c : R) (u : I → R) :
    stack n (update v i (c • u)) = c • stack n (update v i u) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [stack,update_self,Fin.tail_update_zero,map_smul,LinearMap.smul_apply]
    | succ i => simp only [stack,update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,ih,map_smul]

theorem stack_zero (v : Fin n → I → R) (i : Fin n) (he : v i = 0) : stack n v = 0 := by
  have h := stack_smul v i (0:R) (v i)
  rwa [zero_smul,← he,update_eq_self,zero_smul] at h

theorem stack_annul (v : Fin n → I → R) (i : Fin n) : raise (v i) (stack n v) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [stack]
    cases i using Fin.cases with
    | zero => exact square ..
    | succ i =>
      have h := pair (v i.succ) (v 0) (stack n (Fin.tail v))
      have hi : raise (v i.succ) (stack n (Fin.tail v)) = 0 := ih (Fin.tail v) i
      rwa [hi,map_zero,add_zero] at h

theorem stack_equal (v : Fin n → I → R) (i j : Fin n) (he : v i = v j) (hi : i ≠ j) : stack n v = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [stack]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j => rw [he]; exact stack_annul (Fin.tail v) j
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [← he]; exact stack_annul (Fin.tail v) i
      | succ j => rw [ih (Fin.tail v) i j he (by simpa using hi),map_zero]

end Raise

/-!
## Words in coordinate differentials
-/

section Words

open Cartan Function

variable {I R : Type} [CommRing R] (D : Frame I R) {n : ℕ}

theorem unit_form : unit ∈ Proper.forms I R 0 := by
  constructor
  · rintro (_|⟨k,u⟩) v i j <;> exact (neg_zero).symm
  · rintro (_|⟨k,u⟩) h
    · exact (h rfl).elim
    · rfl

theorem unit_closed : exterior D unit = 0 := by
  funext t
  cases t with
  | nil => rfl
  | cons i v =>
    rw [exterior_cons,show ins i unit = (0:Form I R) from rfl,map_zero,Pi.zero_apply,sub_zero]
    cases v
    · exact (D i).one
    · exact map_zero _

theorem exterior_form {w : Form I R} (h : w ∈ Proper.forms I R n) : exterior D w ∈ Proper.forms I R (n+1) :=
  ⟨Skew.exterior h.1,fun v hv => at_degree v (fun u hu => h.2 u (by omega))⟩

def word (v : DeRham.Word R n) := stack n (grad D ∘ v)

theorem word_succ (v : DeRham.Word R (n+1)) :
    word D v = raise (grad D (v 0)) (word D (Fin.tail v)) := rfl

theorem word_cons (a : R) (v : DeRham.Word R n) : word D (Fin.cons a v) = raise (grad D a) (word D v) := by
  rw [word_succ,Fin.cons_zero,Fin.tail_cons]

theorem cons_closed (a : R) {w : Form I R} (h : exterior D w = 0) :
    raise (grad D a) w = exterior D (a • w) := by rw [exterior_smul,h,smul_zero,add_zero]; rfl

theorem word_form (h : commute D) (v : DeRham.Word R n) :
    word D v ∈ Proper.forms I R n ∧ exterior D (word D v) = 0 := by
  induction n with
  | zero => exact ⟨unit_form,unit_closed _⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (Fin.tail v)
    rw [word_succ,cons_closed _ _ hb]
    exact ⟨exterior_form _ ((Proper.forms I R n).smul_mem _ ha),Cartan.square h _⟩

theorem grad_sum (a b : R) : grad D (a+b) = grad D a + grad D b := funext fun i => map_add (D i).op _ _

theorem grad_product (a b : R) : grad D (a*b) = a • grad D b + b • grad D a := by
  funext i
  change (D i).op (a*b) = a * (D i).op b + b * (D i).op a
  rw [(D i).product,mul_comm b,add_comm]

variable (K : Type) [Field K] [Algebra K R] (b : ∀ i a, (D i).op (algebraMap K R a) = 0)

include b in
theorem word_rule : DeRham.Rule K (word D (n := n)) where
  equal v i j he hi := stack_equal _ i j (congrArg (grad D) he) hi
  base v i a he := stack_zero _ i (by change grad D (v i) = 0; rw [he]; exact funext fun j => b j a)
  sum v i x y := by simp only [word,comp_update,grad_sum,stack_add]
  mul v i x y := by simp only [word,comp_update,grad_product,stack_add,stack_smul]

end Words

/-!
## Pullback and differential in an ordinary coframe
-/

section Encode

open Cartan Function

namespace Coordinates

variable {K R S I J : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (P : Coordinates K R I) (Q : Coordinates K S J) (n : ℕ)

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

variable [Fintype I] (T : Cartan.Map I J R S)

theorem pull_unit : T.pull unit = unit := by
  funext t
  cases t with
  | nil => exact map_one T.ring
  | cons i t => exact T.degree _ _ (fun u hu => unit_form.2 u (by simp_all))

variable (f : R →ₐ[K] S) (he : T.ring = f.toRingHom) (h : T.Closed P.frame Q.frame)

include he h in
theorem pull_word (v : DeRham.Word R n) : T.pull (word P.frame v) = word Q.frame (f ∘ v) := by
  induction n with
  | zero => exact pull_unit T
  | succ n ih =>
    have hu := word_form _ P.commute (Fin.tail v)
    have hv := word_form _ Q.commute (f ∘ Fin.tail v)
    rw [word_succ,cons_closed _ _ hu.2,← h.exterior ((Cartan.forms _ _).smul_mem _ hu.1.1),T.pull_smul,ih,he,
      ← cons_closed _ _ hv.2,word_succ]
    rfl

include he h in
theorem encode_pull (z : DeRham.Omega K R n) :
    Q.encode n (DeRham.pull f n z) = T.pull (P.encode n z) := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K z
  simp only [DeRham.project_sum,map_sum,DeRham.pull_smul,map_smul,encode_symbol,DeRham.pull_symbol,T.pull_smul,
    P.pull_word Q T f he h,he]
  rfl

end Coordinates

end Encode

end
end SharpPeriods.Coframe
