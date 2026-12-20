module

public import PeriodPureSubcover.Layers

@[expose] public section

/-! # Acyclicity of the deleted subcomplex in each form filtration step -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSubcover
open Cech AlgebraicPairs Embeddings Leray Hartshorne
variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K}
  {U W : Set (Index l)}
variable {p : ℕ} {x y : A.cochains.Cochain}

theorem above_add (hx : Above A p x) (hy : Above A p y) : Above A p (x+y) :=
  fun n hn => by rw [Pi.add_apply,hx n hn,hy n hn,add_zero]

theorem above_sub (hx : Above A p x) (hy : Above A p y) : Above A p (x-y) :=
  fun n hn => by rw [Pi.sub_apply,hx n hn,hy n hn,sub_self]

def row (A : Covering l K) (p : ℕ) (x : A.cochains.Cochain) : A.cochains.Cochain :=
  fun n i => if n = p then x n i else 0

theorem row_H (x : A.cochains.Cochain) (p : ℕ) :
    A.cochains.H (row A p x) = row A p (A.cochains.H x) := by
  funext n i
  simp only [Algebras.H_apply,row]
  by_cases e : n = p
  · simp only [ite_eq_left e]
  simp only [ite_eq_right e,map_zero,Finset.sum_const_zero]

theorem row_supp (h : x ∈ supported A U) (p : ℕ) : row A p x ∈ supported A U :=
  fun n i he => by simp only [row,h n i he,ite_self]

theorem step (h : Horizontal A U) (hx : x ∈ supported A U) (hc : x ∈ A.cochains.cycles k)
    (hp : Above A p x) :
    ∃ y ∈ supported A U, Before A k y ∧ Above A p y ∧ Above A (p+1) (x-A.cochains.D y) := by
  have g : row A p x ∈ A.cochains.grade k := fun n i he => by simp only [row,hc.1 n i he,ite_self]
  have e : A.cochains.H (row A p x) = 0 := by
    rw [row_H]
    funext n i
    by_cases eq : n = p
    · subst n; simp only [row,ite_true,hp.closed hc.2,Pi.zero_apply]
    exact ite_eq_right eq
  obtain ⟨u,hu,hb,he⟩ := h k _ (row_supp hx p) g e
  let y := row A p u
  have hy : Above A p y := fun n hn => funext fun _ => ite_eq_right hn.ne
  refine ⟨y,row_supp hu p,fun n i hn => by simp only [y,row,hb n i hn,ite_self],hy,fun n hn => ?_⟩
  by_cases eq : n < p
  · exact above_sub hp hy.d n eq
  have : n = p := by omega
  subst n
  change x p - (A.cochains.V y p + A.cochains.H y p) = 0
  rw [hy.vertical le_rfl,zero_add,sub_eq_zero]
  funext i
  simp only [y,row_H,he,row,ite_true]

def Filtered (A : Covering l K) (U : Set (Index l)) := ∀ k p x,
  x ∈ supported A U → x ∈ A.cochains.cycles k → Above A p x →
    ∃ y ∈ supported A U, Before A k y ∧ Above A p y ∧ A.cochains.D y = x

theorem filtered (h : Horizontal A U) (hs : Upper U) : Filtered A U := by
  intro k p x hx hc hp
  have hq (q : ℕ) : ∃ y ∈ supported A U, Before A k y ∧ Above A p y ∧
      Above A (p+q) (x-A.cochains.D y) := by
    induction q with
    | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ _ => rfl,fun _ _ => rfl,by simpa using hp⟩
    | succ q ih =>
      obtain ⟨y,hy,hb,ha,he⟩ := ih
      obtain ⟨z,hz,hc',hd,hf⟩ := step h (Submodule.sub_mem _ hx (hs.d hy))
        (Submodule.sub_mem _ hc hb.cycle) he
      refine ⟨y+z,Submodule.add_mem _ hy hz,hb.add hc',above_add ha (fun n hn => hd n (by omega)),?_⟩
      rwa [map_add,sub_add_eq_sub_sub]
  obtain ⟨y,hy,hb,ha,he⟩ := hq (k+1)
  have hr := he.ends (Submodule.sub_mem _ hc hb.cycle).1 (by omega)
  exact ⟨y,hy,hb,ha,(sub_eq_zero.mp hr).symm⟩

end SharpPeriods.PureSubcover
