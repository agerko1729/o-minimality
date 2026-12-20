module

public import PeriodPureSpan.Horizontal

@[expose] public section

/-! # Reduction of off-diagonal vanishing on a two-chart curve -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSpan
open Cech AlgebraicPairs AlgebraicBundleCech AlgebraicBundleDiagram DeRham

variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering 2 K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]

open PureDegeneration PureForms
def single (i : I) (n : ℕ) (a : Omega K (A.ring i) n) : (S A).rel.E :=
  Pi.single i (Pi.single n a)

@[simp] theorem single_same (i n a) : single A i n a i n = a := by
  rw [single,Pi.single_eq_same,Pi.single_eq_same]

theorem single_ne {i j} (h : i ≠ j) (n a m) : single A i n a j m = 0 := by
  rw [single,Pi.single_eq_of_ne h.symm];rfl

theorem single_other (i n a m) (h : m ≠ n) : single A i n a i m = 0 := by
  rw [single,Pi.single_eq_same,Pi.single_eq_of_ne h]

theorem supported {x : (S A).rel.E} {k} (hx : (S A).grade.part k x = x) {i : I} {n}
    (h : n + level i ≠ k) : x i n = 0 := by
  rw [←hx,Rings.part,ite_eq_right h]

def Surj (n : ℕ) := ∀ w,∃ x y,pull (v A) n y - pull (u A) n x = w
def Inj (n : ℕ) := ∀ x y,pull (u A) n x = pull (v A) n y → x=0 ∧ y=0

theorem onto_row (h : Absolute A) {n} (g : Surj A n) : RowExact (S A) (n+1) n := by
  intro x hx _
  obtain ⟨a,b,e⟩ := g (x joint n)
  let y := single A west n a + single A east n b
  refine ⟨y,coords A h ?_ ?_ ?_⟩
  · rw [level_zero A y west degree_w,supported A hx (by simp)]; rfl
  · rw [level_zero A y east degree_e,supported A hx (by simp)]; rfl
  rw [horizontal]
  have hw : y west n = a := by
    unfold y
    rw [Pi.add_apply,Pi.add_apply,single_same,single_ne A we.symm,add_zero]
  have he : y east n = b := by
    unfold y
    rw [Pi.add_apply,Pi.add_apply,single_same,single_ne A we,zero_add]
  rw [hw,he,e]

theorem zero_row (h : Absolute A) {n} (g : Inj A n) : RowExact (S A) n n := by
  intro x hx hv
  have eq : (S A).block.h x joint n = 0 := congrFun hv joint
  rw [horizontal,sub_eq_zero] at eq
  obtain ⟨a,b⟩ := g _ _ eq.symm
  refine ⟨0,?_⟩
  rw [map_zero]
  exact coords A h a.symm b.symm (supported A hx (by simp)).symm

theorem sparse (h : Absolute A) {k n} (a : k ≠ n) (b : k ≠ n+1) : RowExact (S A) k n := by
  intro x hx _
  refine ⟨0,?_⟩
  rw [map_zero]
  apply coords A h
  · exact (supported A hx (by simpa using Ne.symm a)).symm
  · exact (supported A hx (by simpa using Ne.symm a)).symm
  exact (supported A hx (by simpa using Ne.symm b)).symm

theorem beyond (h : Curve A) (k n : ℕ) (g : 1<n) : RowExact (S A) k n :=
  fun _ _ _ => ⟨0,funext fun i => (h i n g).elim _ _⟩

theorem rows (a : Absolute A) (b : Curve A) (c : Surj A 0) (e : Inj A 1)
    (k n : ℕ) (h : 2*n ≠ k) : RowExact (S A) k n := by
  by_cases t : 1<n
  · exact beyond A b k n t
  by_cases u : k=n
  · have : n=1 := by omega
    subst n;subst k;exact zero_row A a e
  by_cases v : k=n+1
  · have : n=0 := by omega
    subst n;subst k;exact onto_row A a c
  exact sparse A a u v

end SharpPeriods.PureSpan
