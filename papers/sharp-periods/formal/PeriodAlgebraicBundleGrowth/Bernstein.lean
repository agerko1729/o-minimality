module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Filtered actions in characteristic zero -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth

variable (K M : Type) [Field K] [AddCommGroup M] [Module K M]

/-- A filtration by finite-dimensional vector spaces. -/
structure Tower where
  F : ℕ → Submodule K M
  mono : Monotone F
  finite : ∀ i, Module.Finite K (F i)

namespace Tower
attribute [instance] finite
variable {K M} (V : Tower K M)

def size (k : ℕ) := Module.finrank K (V.F k)
theorem grows : Monotone V.size := fun _ _ e => Submodule.finrank_mono (V.mono e)

def Steps (m : ℕ) (D : Module.End K M) := ∀ k v, v ∈ V.F k → D v ∈ V.F (k+m)
def Kills (m : ℕ) (D : Module.End K M) := ∀ v ∈ V.F m, D v = 0
def Separate {I : Type} [Fintype I] (m : ℕ) (D : I → Module.End K M) :=
  ∀ c : I → K, V.Kills m (∑ i, c i • D i) → ∀ i, c i = 0

variable {V} {m n : ℕ} {D E : Module.End K M}

theorem Steps.mono (h : V.Steps m D) (e : m ≤ n) : V.Steps n D :=
  fun k v hv => V.mono (Nat.add_le_add_left e k) (h k v hv)

theorem Steps.one : V.Steps 0 (1 : Module.End K M) := fun _ _ h => h

theorem Steps.neg (h : V.Steps m D) : V.Steps m (-D) := fun _ _ e => (V.F _).neg_mem (h _ _ e)

theorem Steps.mul (h : V.Steps m D) (g : V.Steps n E) : V.Steps (n+m) (D*E) := by
  intro k v hv
  rw [← Nat.add_assoc]
  exact h _ _ (g _ _ hv)

theorem Steps.pow (h : V.Steps 1 D) (j : ℕ) : V.Steps j (D^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one
  | succ j ih => rw [pow_succ']; exact h.mul ih

theorem Kills.lower (h : V.Kills n D) (e : m ≤ n) : V.Kills m D := fun v hv => h v (V.mono e hv)

def bracket (D : Module.End K M) : Module.End K M →ₗ[K] Module.End K M where
  toFun P := D * P - P * D
  map_add' _ _ := by rw [mul_add,add_mul,add_sub_add_comm]
  map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc,smul_sub]; rfl

theorem lowers (h : V.Steps 1 D) (g : V.Kills (m+1) E) : V.Kills m (bracket D E) := by
  intro v hv
  change D (E v) - E (D v) = 0
  rw [g.lower (Nat.le_succ m) v hv,g _ (h m v hv),map_zero,sub_zero]

theorem bracket_mul (D A B : Module.End K M) :
    bracket D (A*B) = bracket D A * B + A * bracket D B := by
  change D*(A*B)-(A*B)*D = (D*A-A*D)*B + A*(D*B-B*D)
  rw [sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc,sub_add_sub_cancel]

theorem bracket_zero (h : Commute D E) : bracket D E = 0 := sub_eq_zero.mpr h.eq

theorem bracket_pow (h : bracket D E = 1) (n : ℕ) :
    bracket D (E^(n+1)) = ((n+1:ℕ):K) • E^n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,bracket_mul,ih,h,smul_mul_assoc,← pow_succ,mul_one]
    rw [Nat.cast_succ (n+1),add_smul,one_smul]

theorem shifted (h : bracket D E = 1) (n : ℕ) (a : Module.End K M) (ha : Commute D a) :
    bracket D (E^(n+1)*a) = ((n+1:ℕ):K) • (E^n*a) := by
  rw [bracket_mul,bracket_zero ha,bracket_pow h,smul_mul_assoc,mul_zero,add_zero]

end Tower

end SharpPeriods.AlgebraicBundleGrowth


end

/-! ## Separating powers by a dual commutator -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Tower

variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  {V : Tower K M} {q : ℕ} {X D : Module.End K M} {I : Type} [Fintype I] {u : I → Module.End K M}

def raise (X : Module.End K M) (u : I → Module.End K M) (k : ℕ) (p : Fin (k+1) × I) := X^p.1.val * u p.2

theorem coefficients (hd : V.Steps 1 D) (h : bracket D X = 1) (hu : ∀ i, Commute D (u i))
    (hi : V.Separate q u) (k : ℕ) (a : Fin (k+1) → I → K)
    (e : V.Kills (q+k) (∑ j, ∑ i, a j i • (X^j.val * u i))) : ∀ j i, a j i = 0 := by
  induction k with
  | zero =>
    intro j
    rw [Fin.eq_zero j]
    apply hi
    rw [Fin.sum_univ_succ] at e
    simpa using e
  | succ k ih =>
    let c := fun (j : Fin (k+1)) i => a j.succ i * ((j.val+1:ℕ):K)
    have hh : V.Kills (q+k) (∑ j, ∑ i, c j i • (X^j.val * u i)) := by
      have he := lowers (m := q+k) hd e
      rw [Fin.sum_univ_succ,map_add] at he
      simp only [Fin.val_zero,pow_zero,one_mul,map_sum,map_smul,bracket_zero (hu _),smul_zero,
        Finset.sum_const_zero,zero_add,Fin.val_succ,shifted h _ _ (hu _),smul_smul] at he
      exact he
    have ht (j : Fin (k+1)) (i : I) : a j.succ i = 0 :=
      (mul_eq_zero.mp (ih c hh j i)).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    rw [Fin.sum_univ_succ] at e
    simp only [Fin.val_zero,pow_zero,one_mul,ht,zero_smul,Finset.sum_const_zero,add_zero] at e
    exact Fin.cases (hi _ (e.lower (Nat.le_add_right q (k+1)))) ht

theorem Separate.raise (hi : V.Separate q u) (hd : V.Steps 1 D) (h : bracket D X = 1)
    (hu : ∀ i, Commute D (u i)) (k : ℕ) : V.Separate (q+k) (raise X u k) := by
  intro a e p
  rw [Fintype.sum_prod_type] at e
  exact coefficients hd h hu hi k (fun j i => a (j,i)) e p.1 p.2

variable {A : Type} (T S : A → Module.End K M)

def Coordinates := ∀ i j, bracket (S i) (T j) = if i=j then 1 else 0

def Acts (V : Tower K M) (D : A → Module.End K M) := ∀ i, V.Steps 1 (D i)

variable (h : Coordinates T S) (hT : V.Acts T) (hS : V.Acts S)

include h hT hS in
/-- Ordered products with bounded powers act independently already on
a finite level of a nonzero filtered representation. -/
theorem ordered (hv : V.F 0 ≠ ⊥) (k : ℕ) (s : Finset A) :
    ∃ (I : Type) (_ : Fintype I) (u : I → Module.End K M),
      Fintype.card I = (k+1)^s.card ∧ V.Separate (k*s.card) u ∧
      (∀ i, V.Steps (k*s.card) (u i)) ∧ ∀ j ∉ s, ∀ i, Commute (S j) (u i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => 1,by simp,?_,fun _ => Steps.one,fun _ _ _ => Commute.one_right _⟩
    obtain ⟨v,hm,hn⟩ := (Submodule.ne_bot_iff _).mp hv
    intro a e i
    have hz := e v hm
    have e : a i • v = 0 := by simpa only [Fintype.sum_unique,LinearMap.smul_apply,Module.End.one_apply] using hz
    exact (smul_eq_zero.mp e).resolve_right hn
  | @insert b s hb ih =>
    rw [Finset.card_insert_of_notMem hb,Nat.mul_succ]
    obtain ⟨I,hI,u,hc,hi,hg,he⟩ := ih
    refine ⟨Fin (k+1) × I,inferInstance,raise (T b) u k,?_,?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin,hc,pow_succ']
    · exact hi.raise (hS b) (by simp [h b b]) (he b hb) k
    · intro p
      exact (((hT b).pow p.1.val).mono (Nat.le_of_lt_succ p.1.isLt)).mul (hg p.2)
    intro j hj p
    have hjs : j ∉ s := fun z => hj (Finset.mem_insert_of_mem z)
    have hjb : j ≠ b := fun z => hj (z.symm ▸ Finset.mem_insert_self _ _)
    have hz : bracket (S j) (T b) = 0 := by rw [h j b,ite_eq_right hjb]
    have hm : Commute (S j) (T b) := sub_eq_zero.mp hz
    exact (hm.pow_right _).mul_right (he _ hjs _)

end SharpPeriods.AlgebraicBundleGrowth.Tower


end

/-! ## The Bernstein inequality for a finite filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Tower

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {V : Tower K M}

theorem Separate.bound {q : ℕ} {I : Type} [Fintype I] {u : I → Module.End K M} (hi : V.Separate q u)
    (hg : ∀ i, V.Steps q (u i)) : Fintype.card I ≤ V.size q * V.size (q+q) := by
  let t (i) : V.F q →ₗ[K] V.F (q+q) :=
    (u i).restrict fun x h => hg i q x h
  have h : LinearIndependent K t := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    refine hi c fun v hv => ?_
    have eqn := congrArg (fun f : V.F q →ₗ[K] V.F (q+q) => (V.F (q+q)).subtype (f ⟨v,hv⟩)) hc
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_sum,map_smul,map_zero] at eqn
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    exact eqn
  have hh := h.fintype_card_le_finrank
  rwa [Module.finrank_linearMap] at hh

variable [CharZero K] {A : Type} [Fintype A] {T S : A → Module.End K M}

theorem bernstein (h : Coordinates T S) (hT : V.Acts T) (hS : V.Acts S)
    (hv : V.F 0 ≠ ⊥) (n : ℕ) (hn : Fintype.card A = n+n) (k : ℕ) :
    (k+1)^n ≤ V.size (4*n*k) := by
  have hu := ordered T S h hT hS hv k Finset.univ
  rw [Finset.card_univ,hn] at hu
  obtain ⟨I,hI,u,hc,hi,hg,_⟩ := hu
  have H := hi.bound hg
  have he : k*(n+n)+k*(n+n) = 4*n*k := by ring
  rw [hc,pow_add,he] at H
  have e := V.grows (show k*(n+n) ≤ 4*n*k by rw [← he]; exact Nat.le_add_right _ _)
  by_contra! hf
  exact (Nat.mul_self_lt_mul_self hf).not_ge (H.trans (Nat.mul_le_mul_right _ e))

end SharpPeriods.AlgebraicBundleGrowth.Tower
