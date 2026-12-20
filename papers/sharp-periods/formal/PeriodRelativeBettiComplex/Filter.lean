module

public import PeriodRelativeBettiComplex.Rows

@[expose] public section

/-!
# Finite support and elimination of the highest homogeneous component
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Rows

variable (R : Rows) {k : ℤ}

def short (n : ℕ) (x : R.V) := ∀ i, n ≤ i → x i = 0

theorem short_sub {n} {x y : R.V} (hx : R.short n x) (hy : R.short n y) : R.short n (x-y) :=
  fun i hi => by simp [hx i hi,hy i hi]

theorem short_d {n} {x : R.V} (h : R.short n x) : R.short n (R.d x) :=
  fun i hi => by simp [d_eq,h i hi,h (i+1) (by omega)]

theorem short_cut {n} {x : R.V} (h : R.short (n+1) x) (he : x n = 0) : R.short n x := by
  intro i hi
  rcases hi.eq_or_lt with rfl | e
  · exact he
  exact h i e

theorem short_top {n} {x : R.V} (h : R.short (n+1) x) :
    R.d x n = sign n • (R.row n).d (x n) := by simp [d_eq,h _ le_rfl]

theorem short_grade {n} {x : R.V} (h : x ∈ R.grade k) (hn : k < (n : ℕ)) : R.short n x :=
  fun i hi => (R.row i).neg_zero (h i) (by omega)

def unit (n : ℕ) (x : (R.row n).V) : R.V := Pi.single n x

@[simp] theorem unit_self (n) (x : (R.row n).V) : R.unit n x n = x := Pi.single_eq_same _ _

theorem unit_short (n) (x : (R.row n).V) : R.short (n+1) (R.unit n x) :=
  fun i hi => Pi.single_eq_of_ne (by omega) _

theorem unit_grade {n} {x : (R.row n).V} (h : x ∈ (R.row n).grade (k-n)) : R.unit n x ∈ R.grade k := by
  intro i
  by_cases e : i = n
  · subst i; rw [unit_self];exact h
  rw [unit,Pi.single_eq_of_ne e]
  exact Submodule.zero_mem _

theorem kill {n} {x : R.V} (hx : R.short (n+1) x)
    {a : (R.row n).V} (ha : (R.row n).d a = x n) :
    R.short n (x - R.d (R.unit n (sign n • a))) := by
  have h := R.unit_short n (sign n • a)
  refine R.short_cut (R.short_sub hx (R.short_d h)) ?_
  rw [Pi.sub_apply,R.short_top h,R.unit_self,map_smul,smul_smul,sign_sq,one_smul,ha,sub_self]

theorem highest {n} {x : R.V} (h : x ∈ R.total.cycles k) (e : R.short (n+1) x) :
    x n ∈ (R.row n).cycles (k-n) := by
  refine ⟨h.1 n,?_⟩
  have he : sign n • (R.row n).d (x n) = 0 := (R.short_top e).symm.trans (congr_fun h.2 n)
  change (R.row n).d (x n) = 0
  simpa [smul_smul] using congrArg (sign n • ·) he

theorem vanishes_short (h : ∀ i, (R.row i).Acyclic) (n : ℕ) {x : R.V}
    (hx : x ∈ R.total.cycles k) (hn : R.short n x) : x ∈ R.total.bounds k := by
  induction n generalizing x with
  | zero => rw [show x = 0 from funext fun i => hn i (Nat.zero_le _)];exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨a,ha,hd⟩ := h n _ (R.highest hx hn)
    let y := R.unit n (sign n • a)
    have hy : R.d y ∈ R.total.bounds k := by
      refine ⟨y,R.unit_grade (Submodule.smul_mem _ _ ?_),rfl⟩
      rwa [show k+1-↑n = k-↑n+1 by omega]
    have hh := ih ((R.total.cycles _).sub_mem hx (R.total.closed k hy)) (R.kill hn hd)
    exact sub_add_cancel x (R.d y) ▸ (R.total.bounds _).add_mem hh hy

theorem vanishes (h : ∀ i, (R.row i).Acyclic) : R.total.Acyclic :=
  fun k _ hx => R.vanishes_short h (k.toNat+1) hx (R.short_grade hx.1 (by omega))

end Rows

end SharpPeriods.Hyperdescent
