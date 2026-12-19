module

public import PeriodGauss.Arithmetic
public import PeriodGauss.Cohomology
public import PeriodGauss.Jacobian

@[expose] public section

/-!
# Relative forms in horizontal étale coordinates
-/

namespace SharpPeriods.Gauss

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Prime powers and the Čech filtration
-/

section Tri

open Function

variable {I : Type*} {V : I → Type*} [∀ j, AddCommGroup (V j)] {s : ℕ} (degree : I → Fin s)
  (T : (∀ j, V j) →+ (∀ j, V j)) (U : ∀ j, V j →+ V j)

/-- The Čech degree may be shared by many entries of the
cochain. No estimate on their number is needed. -/
def Above (k : ℕ) (x : ∀ j, V j) := ∀ j, (degree j).val < k → x j = 0

def Triangular := ∀ j x, Above degree (degree j).val x → T x j = U j (x j)

variable {degree T U}

theorem Above.mono {x : ∀ j, V j} {k l : ℕ} (h : Above degree k x) (hl : l ≤ k) : Above degree l x :=
  fun j hj => h j (hj.trans_le hl)

theorem Triangular.stable (h : Triangular degree T U) (k : ℕ) : MapsTo T {x | Above degree k x} {x | Above degree k x} :=
  fun x hx j hj => by rw [h j x (hx.mono hj.le),hx j hj,map_zero]

theorem Triangular.iterate (h : Triangular degree T U) {j : I} {x : ∀ j, V j}
    (hx : Above degree (degree j).val x) (m : ℕ) : (T^[m] x) j = (U j)^[m] (x j) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',h j _ ((h.stable _).iterate m hx),ih,iterate_succ_apply']

variable (h : Triangular degree T U) {p : ℕ} (hd : ∀ j x, ∃ y : V j, (U j)^[p] x = p • y)

include h hd in
theorem Triangular.advance {k : ℕ} {x : ∀ j, V j} (hx : Above degree k x) :
    ∃ y : ∀ j, V j, Above degree (k+1) (T^[p] x - p • y) := by
  choose y hy using hd
  refine ⟨fun j => y j (x j),fun j hj => ?_⟩
  have he := h.iterate (hx.mono (Nat.lt_succ_iff.mp hj)) p
  change (T^[p] x) j - p • y j (x j) = 0
  rw [he,hy,sub_self]

include h hd in
theorem Triangular.iterates (x : ∀ j, V j) (k : ℕ) :
    ∃ y : ∀ j, V j, Above degree k (T^[p*k] x - p • y) := by
  induction k with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := h.advance hd hy
    refine ⟨T^[p] y + z,?_⟩
    have he : T^[p*k] x = (T^[p*k] x - p • y) + p • y := (sub_add_cancel ..).symm
    rw [Nat.mul_succ,add_comm (p*k),iterate_add_apply,he,Gauss.iterate_add,iterate_nsmul,smul_add]
    convert hz using 1
    abel

include h hd in
theorem Triangular.divisible (x : ∀ j, V j) : ∃ y : ∀ j, V j, T^[p*s] x = p • y := by
  obtain ⟨y,hy⟩ := h.iterates hd x s
  exact ⟨y,sub_eq_zero.mp (funext fun j => hy j (degree j).isLt)⟩

end Tri

/-!
## Relative forms in horizontal étale coordinates
-/

section Model

open SharpPeriods.Lattice Descent Horizontal.Principal Function

variable {K : Type} {M : Type*} [Field K] [AddCommGroup M] [Module K M] {n s : ℕ}
  {D : Calculus K (Fin n)} {C : Groups K M} (L : Lift C D) {S : Subring K} (Λ : Submodule S M)
  {J : Type*} {R : J → Type*} [∀ j, CommRing (R j)]

/-- Coefficients of integral forms, grouped by Čech degree.
Here the diagonal differentiates in coordinates in which the
relative elements dx or dlog(x) are horizontal. Changes of
relative frame and lift can occur in all lower-degree columns. -/
structure Charts (degree : J → Fin s) (R : J → Type*) [∀ j, CommRing (R j)] where
  represent : (∀ j, R j) →+ M
  integral : ∀ x, represent x ∈ Λ
  onto : ∀ x ∈ Λ, ∃ y, represent y = x
  act : Fin n → (∀ j, R j) →+ (∀ j, R j)
  action : ∀ i x, represent (act i x) = L.op i (represent x)
  deriv : ∀ (_ : Fin n) j, RingDerivative (R j)
  diagonal : ∀ i, Triangular degree (act i) (fun j => (deriv i j).op)

namespace Charts

variable {L Λ} {degree : J → Fin s} (T : Charts L Λ degree R)

theorem iterate (i : Fin n) (x : ∀ j, R j) (m : ℕ) :
    T.represent ((T.act i)^[m] x) = (L.op i)^[m] (T.represent x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',iterate_succ_apply',T.action,ih]

variable {A : Type*} [CommRing A] (X : ∀ j, Coordinates A (R j))

def Ordinary := ∀ i j, (X j).Ordinary (T.deriv i j)

theorem ordinary_divisible (ho : T.Ordinary X) : L.Divisible S Λ (fun _ _ => s) := by
  refine Eventually.of_forall fun p hp i x hx _ => ?_
  obtain ⟨y,rfl⟩ := T.onto x hx
  obtain ⟨z,hz⟩ := (T.diagonal i).divisible (fun j v => (ho i j).divisible hp v) y
  refine ⟨T.represent z,T.integral z,?_⟩
  rw [← T.iterate,hz,map_nsmul,sub_self]
  exact C.exact.zero_mem

variable [CharZero K] [Algebra (FunctionField n) K] {d r : ℕ} (E : Descent.Basis (FunctionField n) K d)
  (hD : Extends D ordinary) (F : Descent.Basis K C.Cohomology r)

include E hD in
theorem arithmetic (ho : T.Ordinary X) (hf : C.Finite S Λ) : L.connection.Arithmetic F :=
  (T.ordinary_divisible X ho).arithmetic F E hD hf

end Charts

end Model

end
end SharpPeriods.Gauss
