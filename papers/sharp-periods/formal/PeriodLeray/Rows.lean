module

public import PeriodRefinement.Change

@[expose] public section

/-! # Supported rows of the completed complex -/

noncomputable section
set_option autoImplicit false
open Set SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Hartshorne
open scoped Classical
namespace SharpPeriods.Leray

variable {l n k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K) (U : Set (Index l))

def Upper := ∀ i j, Le i j → i ∈ U → j ∈ U

def supported : Submodule K A.cochains.Cochain where
  carrier := {u | ∀ n i, i ∉ U → u n i = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hx hy := fun n i hi => by rw [Pi.add_apply,Pi.add_apply,hx n i hi,hy n i hi,add_zero]
  smul_mem' _ _ hx := fun n i hi => by rw [Pi.smul_apply,Pi.smul_apply,hx n i hi,smul_zero]

def Above (p : ℕ) (u : A.cochains.Cochain) := ∀ n < p, u n = 0

def Rows := ∀ u ∈ supported A U, ∀ n, A.cochains.H u n = 0 →
  ∃ x ∈ supported A U, A.cochains.H x n = u n

def Acyclic := ∀ k, ∀ u ∈ supported A U, u ∈ A.cochains.cycles k →
  ∃ x ∈ supported A U, x ∈ A.cochains.grade k.pred ∧ (k = 0 → x = 0) ∧ A.cochains.D x = u

variable {A U} {u : A.cochains.Cochain}

theorem Upper.horizontal (h : Upper U) (hu : u ∈ supported A U) : A.cochains.H u ∈ supported A U := by
  intro n j hj
  rw [Algebras.H_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases he : Adj i j
  · rw [hu n i (mt (h i j he.subset) hj),map_zero]
  rw [Refinement.edge,coefficient_zero he,map_zero,zero_smul,LinearMap.zero_apply]

theorem support_vertical (hu : u ∈ supported A U) : A.cochains.V u ∈ supported A U := by
  intro n j hj
  cases n with
  | zero => exact Algebras.V_zero ..
  | succ n => rw [Algebras.V_succ,hu n j hj,map_zero,smul_zero]

theorem Upper.d (h : Upper U) (hu : u ∈ supported A U) : A.cochains.D u ∈ supported A U :=
  Submodule.add_mem _ (support_vertical hu) (h.horizontal hu)

namespace Above

variable {p : ℕ} (h : Above A p u)
include h

theorem vertical (hn : n ≤ p) : A.cochains.V u n = 0 := by
  funext j
  cases n with
  | zero => exact Algebras.V_zero ..
  | succ n => rw [Algebras.V_succ,h n hn,Pi.zero_apply,map_zero,smul_zero];rfl

theorem d : Above A p (A.cochains.D u) := by
  intro n hn
  change A.cochains.V u n + A.cochains.H u n = 0
  rw [h.vertical hn.le,zero_add]
  funext j
  rw [Algebras.H_apply,h n hn]
  simp only [Pi.zero_apply,map_zero,Finset.sum_const_zero]

theorem closed (hu : A.cochains.D u = 0) : A.cochains.H u p = 0 := by
  have he : A.cochains.V u p + A.cochains.H u p = 0 := congrFun hu p
  rwa [h.vertical le_rfl,zero_add] at he

theorem ends (hu : u ∈ A.cochains.grade k) (hk : k < p) : u = 0 := by
  funext n j
  by_cases hn : n < p
  · exact congrFun (h n hn) j
  exact hu n j (by omega)

end Above

end SharpPeriods.Leray


end

/-! # Horizontal acyclicity implies acyclicity of the total complex -/

noncomputable section
set_option autoImplicit false
open Set SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Hartshorne
open scoped Classical
namespace SharpPeriods.Leray

variable {l n p k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A : Covering l K} {U : Set (Index l)}

def Before (A : Covering l K) (k : ℕ) (x : A.cochains.Cochain) :=
  ∀ n j, n + (shape l).level j + 1 ≠ k → x n j = 0

variable {x y u : A.cochains.Cochain}

theorem Before.add (h : Before A k x) (g : Before A k y) : Before A k (x+y) :=
  fun n j hp => by rw [Pi.add_apply,Pi.add_apply,h n j hp,g n j hp,add_zero]

theorem Before.grade (h : Before A k x) : x ∈ A.cochains.grade k.pred :=
  fun n j hp => h n j (by intro he;apply hp;rw [← he,Nat.pred_succ])

theorem Before.zero (h : Before A k x) (hk : k = 0) : x = 0 :=
  funext fun n => funext fun j => h n j (by omega)

theorem Before.cycle (h : Before A k x) : A.cochains.D x ∈ A.cochains.cycles k := by
  cases k with
  | zero => rw [h.zero rfl,map_zero];exact Submodule.zero_mem _
  | succ k => exact A.cochains.complex A.cancel (k+1) ⟨x,h.grade,rfl⟩

def cut (A : Covering l K) (k p : ℕ) (x : A.cochains.Cochain) : A.cochains.Cochain :=
  fun n j => if n = p ∧ n + (shape l).level j + 1 = k then x n j else 0

theorem cut_row (hx : A.cochains.H x p = u p) (hu : u ∈ A.cochains.grade k) :
    A.cochains.H (cut A k p x) p = u p := by
  funext j
  by_cases hj : p + (shape l).level j = k
  · rw [← hx,Algebras.H_apply,Algebras.H_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (shape l).level j = (shape l).level i+1
    · rw [cut,ite_eq_left (by omega)]
    rw [Algebras.edge_zero _ _ _ _ hi,LinearMap.zero_apply,LinearMap.zero_apply]
  rw [Algebras.H_apply,hu _ _ hj]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : (shape l).level j = (shape l).level i+1
  · rw [cut,ite_eq_right (by omega),map_zero]
  rw [Algebras.edge_zero _ _ _ _ hi,LinearMap.zero_apply]

namespace Rows

variable (h : Rows A U) (hu : u ∈ supported A U) (hc : u ∈ A.cochains.cycles k)

include h hu hc in
theorem step (ha : Above A p u) :
    ∃ x ∈ supported A U, Before A k x ∧ Above A (p+1) (u-A.cochains.D x) := by
  obtain ⟨x,hx,he⟩ := h u hu p (ha.closed hc.2)
  let y := cut A k p x
  have hy : Above A p y := fun n hn => funext fun j => ite_eq_right (fun g => hn.ne g.1)
  refine ⟨y,fun n j hj => by simp only [y,cut,hx n j hj,ite_self],
    fun n j hj => ite_eq_right (fun g => hj g.2),fun n hn => ?_⟩
  change u n - A.cochains.D y n = 0
  by_cases hi : n < p
  · rw [ha n hi,hy.d n hi,sub_self]
  have : n = p := by omega
  subst n
  change u p - (A.cochains.V y p + A.cochains.H y p) = 0
  rw [hy.vertical le_rfl,zero_add,show A.cochains.H y p = u p from cut_row he hc.1,sub_self]

include h hu hc in
theorem truncate (hU : Upper U) (p : ℕ) :
    ∃ x ∈ supported A U, Before A k x ∧ Above A p (u-A.cochains.D x) := by
  induction p with
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ _ => rfl,fun _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ p ih =>
    obtain ⟨x,hx,he,hp⟩ := ih
    obtain ⟨y,hy,hf,hq⟩ := h.step (Submodule.sub_mem _ hu (hU.d hx)) (Submodule.sub_mem _ hc he.cycle) hp
    refine ⟨x+y,Submodule.add_mem _ hx hy,he.add hf,?_⟩
    rwa [map_add,sub_add_eq_sub_sub]

include h in
theorem acyclic (hU : Upper U) : Acyclic A U := by
  intro k u hu hc
  obtain ⟨x,hx,he,hq⟩ := h.truncate hu hc hU (k+1)
  have hg := hq.ends (Submodule.sub_mem _ hc he.cycle).1 (Nat.lt_succ_self _)
  exact ⟨x,hx,he.grade,he.zero,(sub_eq_zero.mp hg).symm⟩

end Rows
end SharpPeriods.Leray
