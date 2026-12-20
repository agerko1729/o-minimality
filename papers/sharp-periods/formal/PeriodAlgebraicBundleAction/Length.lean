module

public import PeriodAlgebraicBundleAction.Symbol

@[expose] public section

/-! # The filtration by derivation length of an algebra of differential operators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

variable {L : Type} [Ring L]

namespace Word
def br (P Q : L) := P*Q - Q*P
theorem flip (P Q : L) : br P Q = -br Q P := by unfold br;abel
theorem add (P Q U : L) : br (P+Q) U = br P U+br Q U := by
  simp only [br,add_mul,mul_add];abel
theorem product (P Q U : L) : br (P*Q) U = P*br Q U + br P U * Q := by
  simp only [br,mul_sub,sub_mul,mul_assoc];abel
theorem null (P : L) : br 0 P = 0 := by simp [br]
end Word
open Word
structure Algebraic (K L : Type) [CommRing K] [Algebra ℂ K] [Ring L] where
  p : K →+* L
  z : Vec K →+ L
  scale : ∀ a u,z (a • u) = p a * z u
  leibniz : ∀ u a,br (z u) (p a) = p (u a)
  flat : ∀ u v,br (z u) (z v) = z (Variation.Coordinates.commutator u v)

namespace Algebraic
variable (T : Algebraic K L)
theorem comm (a b) : br (T.p a) (T.p b) = 0 := by simp [br,← map_mul,mul_comm a b]
theorem formula (F : Frame K) (d : Vec K) :
    T.z d = ∑i,T.p (d (F.t i)) * T.z (F.u i) := by
  conv_lhs => rw [F.expand d,map_sum]
  simp only [T.scale]

/-- Strict filtration by the number of vector fields in a word. -/
inductive Size : ℕ → L → Prop
  | zero (n) : Size n 0
  | scalar (n) (a) : Size (n+1) (T.p a)
  | add {n P Q} : Size n P → Size n Q → Size n (P+Q)
  | left (a) {n P} : Size n P → Size n (T.p a*P)
  | field (d : Vec K) {n P} : Size n P → Size (n+1) (T.z d*P)
namespace Size
variable {T} {P Q : L} {n m : ℕ} (h : T.Size n P)
include h
theorem next : T.Size (n+1) P := by
  induction h with
  | zero => exact zero _
  | scalar => exact scalar _ _
  | add _ _ hp hq => exact hp.add hq
  | left a _ hp => exact hp.left a
  | field d _ hp => exact hp.field d
theorem mono (e : n≤m) : T.Size m P := by
  induction m,e using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.next
theorem neg : T.Size n (-P) := by simpa only [map_neg,map_one,neg_mul,one_mul] using h.left (-1)
theorem sub (q : T.Size n Q) : T.Size n (P-Q) := by rw [sub_eq_add_neg];exact h.add q.neg
theorem mul (q : T.Size m Q) : T.Size (m+n) (P*Q) := by
  induction h with
  | zero => rw [zero_mul];exact zero _
  | scalar n a => exact (q.left a).mono (by omega)
  | add _ _ hp hq => rw [add_mul];exact hp.add hq
  | left a _ hp => rw [mul_assoc];exact hp.left a
  | field d _ hp => rw [mul_assoc];exact hp.field d
theorem small : n=0 → P=0 := by
  induction h with
  | zero => exact fun _ => rfl
  | scalar => omega
  | add _ _ hp hq => exact fun e => by rw [hp e,hq e,zero_add]
  | left a _ hp => exact fun e => by rw [hp e,mul_zero]
  | field => omega
theorem degree : n≤1 → ∃ a,T.p a=P := by
  induction h with
  | zero => exact fun _ => ⟨0,map_zero _⟩
  | scalar => exact fun _ => ⟨_,rfl⟩
  | add _ _ hp hq =>
    intro e;obtain ⟨a,rfl⟩ := hp e;obtain ⟨b,rfl⟩ := hq e;exact ⟨a+b,map_add _ _ _⟩
  | left a _ hp =>
    intro e;obtain ⟨b,rfl⟩ := hp e;exact ⟨a*b,map_mul _ _ _⟩
  | field _ g _ => intro e;rw [g.small (by omega),mul_zero];exact ⟨0,map_zero _⟩
end Size

def words : Subring L where
  carrier := {P | ∃ n,T.Size n P}
  zero_mem' := ⟨0,.zero _⟩
  one_mem' := ⟨1,map_one T.p ▸ .scalar 0 _⟩
  neg_mem' := fun ⟨n,h⟩ => ⟨n,h.neg⟩
  add_mem' := fun ⟨n,h⟩ ⟨m,q⟩ => ⟨m+n,(h.mono (by omega)).add (q.mono (by omega))⟩
  mul_mem' := fun ⟨n,h⟩ ⟨m,q⟩ => ⟨_,h.mul q⟩
theorem field_mem (d) : T.z d ∈ T.words := by
  have h := (Size.scalar (T := T) 0 1).field d
  exact ⟨_,by rwa [map_one,mul_one] at h⟩
theorem scalar_mem (a) : T.p a ∈ T.words := ⟨_,.scalar 0 a⟩
end Algebraic

end SharpPeriods.AlgebraicBundleAction


end

/-! ## Euler contraction lowers derivation length -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

variable {L : Type} [Ring L]

open Word
namespace Algebraic
variable {T : Algebraic K L}
namespace Size
variable {n : ℕ} {P : L} (h : T.Size n P)
theorem sum {I : Type} [Fintype I] {w : I → L} (hw : ∀ i,T.Size n (w i)) :
    T.Size n (∑i,w i) := by
  let W : AddSubgroup L := { carrier := {v | T.Size n v},zero_mem' := .zero _,add_mem' := add,neg_mem' := neg }
  exact W.sum_mem (fun i _ => hw i)
include h in
theorem bracket (a : K) : T.Size (n-1) (br P (T.p a)) := by
  induction h with
  | zero => rw [null];exact zero _
  | scalar => rw [T.comm];exact zero _
  | add _ _ hp hq => rw [Word.add];exact hp.add hq
  | left b _ hp => rw [product,T.comm,zero_mul,add_zero];exact hp.left b
  | @field d m P g hp =>
    cases m with
    | zero => rw [g.small rfl,mul_zero,null];exact zero _
    | succ m =>
      rw [product,T.leibniz]
      exact (hp.field d).add (g.left _)
include h in
theorem lie (d : Vec K) : T.Size n (br P (T.z d)) := by
  induction h with
  | zero => rw [null];exact zero _
  | scalar => rw [Word.flip,T.leibniz];exact (scalar _ _).neg
  | add _ _ hp hq => rw [Word.add];exact hp.add hq
  | left b g hp => rw [product,Word.flip (T.p b),T.leibniz,neg_mul];exact (hp.left b).add (g.left _).neg
  | field e g hp => rw [product,T.flat];exact (hp.field e).add (g.field _)
end Size

variable (T) (F : Frame K)
def euler (P : L) := ∑i,br P (T.p (F.t i))*T.z (F.u i)
def adj (n : ℕ) (P : L) := n • P - T.euler F P
theorem null (n) : T.adj F n 0 = 0 := by simp [adj,euler,Word.null]
theorem basic (n b) : T.adj F n (T.p b) = T.p (n • b) := by simp [adj,euler,T.comm]
theorem plus (n P Q) : T.adj F n (P+Q) = T.adj F n P + T.adj F n Q := by
  simp only [adj,euler,smul_add,Word.add,add_mul,Finset.sum_add_distrib];abel
theorem scalar (n b P) : T.adj F n (T.p b*P) = T.p b * T.adj F n P := by
  simp only [adj,euler,product,T.comm,zero_mul,add_zero,Finset.mul_sum,mul_sub,mul_assoc,mul_smul_comm]
theorem operator (n d P) :
    T.adj F (n+1) (T.z d*P) = T.z d*T.adj F n P - ∑i,T.p (d (F.t i))*br P (T.z (F.u i)) := by
  have e : (∑i,T.p (d (F.t i))*(T.z (F.u i)*P)) = T.z d * P := by
    rw [T.formula F d,Finset.sum_mul];simp only [mul_assoc]
  simp only [adj,euler,product,T.leibniz,add_mul,Finset.sum_add_distrib,mul_sub,Finset.mul_sum,
    mul_assoc,mul_smul_comm,add_nsmul,one_nsmul]
  simp only [br,mul_sub,Finset.sum_sub_distrib,e];abel

variable {T} {n : ℕ} {P : L}
theorem Size.lower (h : T.Size n P) : T.Size (n-1) (T.adj F (n-1) P) := by
  induction h with
  | zero => rw [null];exact .zero _
  | scalar n a =>
    rw [basic]
    cases n with
    | zero => simp only [Nat.add_sub_cancel,zero_smul,map_zero];exact .zero _
    | succ n => exact .scalar n _
  | add _ _ hp hq => rw [plus];exact hp.add hq
  | left b _ hp => rw [Algebraic.scalar];exact hp.left b
  | @field d m P g hp =>
    cases m with
    | zero => rw [g.small rfl,mul_zero,null];exact .zero _
    | succ m =>
      change T.Size (m+1) (T.adj F (m+1) (T.z d*P))
      rw [operator]
      exact (hp.field d).sub (Size.sum fun i => (g.lie (F.u i)).left _)
end Algebraic

end SharpPeriods.AlgebraicBundleAction
