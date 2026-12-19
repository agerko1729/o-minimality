module

public import PeriodHomotopy.Homotopic

@[expose] public section

/-!
# Lifting from a single column

In the first surviving column of a total
cocycle all entries are vertically closed.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Hartshorne.Algebras
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A B : Covering m K} (f : Hom A B)

structure Columns : Prop where
  onto : ∀ n i, Function.Surjective (f.cell n i)
  zero : ∀ i x, f.cell 0 i x = 0 → A.cochains.next 0 i x = 0 → x = 0
  positive : ∀ n i x, f.cell (n+1) i x = 0 → A.cochains.next (n+1) i x = 0 →
    ∃ y, f.cell n i y = 0 ∧ A.cochains.next n i y = x

namespace Columns

variable {f} (hf : Columns f) {n l : ℕ} {i : (shape m).Node} {u : A.cochains.Cochain}

def Above (l : ℕ) (u : A.cochains.Cochain) := ∀ n i, (shape m).level i < l → u n i = 0

theorem Above.horizontal (h : Above l u) (hi : (shape m).level i ≤ l) (n : ℕ) : A.cochains.H u n i = 0 := by
  rw [H_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : (shape m).level i = (shape m).level j+1
  · rw [h n j (by omega),map_zero]
  rw [edge_zero _ _ _ _ he,LinearMap.zero_apply]

theorem Above.vertical (h : Above l u) (hi : (shape m).level i < l) (n : ℕ) : A.cochains.V u n i = 0 := by
  cases n with
  | zero => exact V_zero ..
  | succ n => rw [V_succ,h n i hi,map_zero,smul_zero]

theorem Above.d (h : Above l u) : Above l (A.cochains.D u) := by
  intro n i hi
  change A.cochains.V u n i + A.cochains.H u n i = 0
  rw [h.vertical hi n,h.horizontal hi.le n,add_zero]

theorem Above.closed (h : Above l u) (hi : (shape m).level i = l) (hu : A.cochains.D u = 0) (n : ℕ) :
    A.cochains.next n i (u n i) = 0 := by
  have he := congrFun (congrFun hu (n+1)) i
  change A.cochains.V u (n+1) i + A.cochains.H u (n+1) i = 0 at he
  rw [V_succ,h.horizontal hi.le,add_zero] at he
  have hg := congrArg (fun x => twist K i • x) he
  rwa [smul_smul,Homotopy.Flow.twist_sq,one_smul,smul_zero] at hg

theorem Above.ends (h : Above (k+1) u) (hu : u ∈ A.cochains.grade k) : u = 0 := by
  funext n i
  by_cases he : (shape m).level i < k+1
  · exact h _ _ he
  exact hu n i (by omega)

include hf in
theorem entry (ha : Above l u) (hx : u ∈ A.cochains.cycles (k+1)) (hy : f.total u = 0) (n : ℕ) (i : (shape m).Node) :
    ∃ z : A.cochains.Space n i, f.cell n i z = 0 ∧ (n+(shape m).level i ≠ k → z = 0) ∧
      ((shape m).level i ≠ l → z = 0) ∧
      ((shape m).level i = l → twist K i • A.cochains.next n i z = u (n+1) i) := by
  by_cases h : (shape m).level i = l
  · by_cases hh : n+(shape m).level i = k
    · have hg : f.cell (n+1) i (u (n+1) i) = 0 := congrFun (congrFun hy (n+1)) i
      obtain ⟨x,h₁,h₂⟩ := hf.positive n i _ hg (ha.closed h hx.2 _)
      exact ⟨twist K i • x,by rw [map_smul,h₁,smul_zero],fun h' => (h' hh).elim,fun h' => (h' h).elim,
        fun _ => by rw [map_smul,h₂,smul_smul,Homotopy.Flow.twist_sq,one_smul]⟩
    exact ⟨0,map_zero _,fun _ => rfl,fun _ => rfl,fun _ => by rw [map_zero,smul_zero,hx.1 (n+1) i (by omega)]⟩
  exact ⟨0,map_zero _,fun _ => rfl,fun _ => rfl,fun h' => (h h').elim⟩

end Columns
end SharpPeriods.FormalSmooth

end

/-!
## Acyclicity of the total kernel

Removing the first surviving column preserves
the kernel and total closedness. In total degree k
only k+1 columns can contribute.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Hartshorne.Algebras
open scoped Classical

namespace SharpPeriods.FormalSmooth.Columns

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k l : ℕ} {A B : Covering m K}
    {f : Hom A B} (hf : Columns f) {u : A.cochains.Cochain} (hc : u ∈ A.cochains.cycles (k+1)) (hk : f.total u = 0)

include hf hc hk in
theorem step (ha : Above l u) :
    ∃ x ∈ A.cochains.grade k, f.total x = 0 ∧ Above (l+1) (u-A.cochains.D x) := by
  choose x hx hy hz hw using hf.entry ha hc hk
  have ht : Above l x := fun n i h => hz n i h.ne
  refine ⟨x,hy,funext fun n => funext fun i => hx n i,fun n i hi => ?_⟩
  change u n i - A.cochains.D x n i = 0
  by_cases h : (shape m).level i < l
  · rw [ha _ _ h,ht.d _ _ h,sub_self]
  have he : (shape m).level i = l := by omega
  change u n i - (A.cochains.V x n i + A.cochains.H x n i) = 0
  rw [ht.horizontal he.le,add_zero,sub_eq_zero]
  cases n with
  | zero =>
    rw [V_zero]
    exact hf.zero i _ (congrFun (congrFun hk 0) i) (ha.closed he hc.2 0)
  | succ n => exact (hw _ _ he).symm

theorem sub_d (h : u ∈ A.cochains.cycles (k+1)) {v : A.cochains.Cochain} (hv : v ∈ A.cochains.grade k) :
    u - A.cochains.D v ∈ A.cochains.cycles (k+1) :=
  Submodule.sub_mem _ h (A.cochains.complex A.cancel (k+1) ⟨v,hv,rfl⟩)

include hf hc hk in
theorem truncate (l : ℕ) : ∃ x ∈ A.cochains.grade k, f.total x = 0 ∧ Above l (u-A.cochains.D x) := by
  induction l with
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ l ih =>
    obtain ⟨x,hx,h₁,h₂⟩ := ih
    have hi : f.total (u-A.cochains.D x) = 0 := by rw [map_sub,f.total_D,hk,h₁,map_zero,sub_self]
    obtain ⟨y,hy,h₃,h₄⟩ := hf.step (sub_d hc hx) hi h₂
    refine ⟨x+y,Submodule.add_mem _ hx hy,by rw [map_add,h₁,h₃,add_zero],?_⟩
    rwa [map_add,sub_add_eq_sub_sub]

include hf hc hk in
theorem primitive : ∃ x ∈ A.cochains.grade k, f.total x = 0 ∧ A.cochains.D x = u := by
  obtain ⟨x,hx,hu,he⟩ := hf.truncate hc hk (k+2)
  exact ⟨x,hx,hu,(sub_eq_zero.mp (he.ends (sub_d hc hx).1)).symm⟩

include hf hk in
theorem degree_zero (h : u ∈ A.cochains.cycles 0) : u = 0 := by
  have ha : Above 0 u := fun _ _ hi => (Nat.not_lt_zero _ hi).elim
  funext n i
  by_cases hn : n+(shape m).level i = 0
  · have : n = 0 := by omega
    subst n
    exact hf.zero i _ (congrFun (congrFun hk 0) i) (ha.closed (by omega) h.2 0)
  exact h.1 n i hn

include hf hk in
theorem exactness (h : u ∈ A.cochains.cycles k) : u ∈ A.cochains.boundaries k := by
  cases k with
  | zero => exact hf.degree_zero hk h
  | succ k =>
    obtain ⟨x,hx,_,he⟩ := hf.primitive h hk
    exact ⟨x,hx,he⟩

end SharpPeriods.FormalSmooth.Columns

end

/-!
## Acyclic surjections of Čech de Rham complexes

Lift cochains degree by degree and correct the
differential using a primitive in the kernel.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical

namespace SharpPeriods.FormalSmooth.Columns

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A B : Covering m K}
    {f : Hom A B} (h : Columns f)

include h in
theorem lift {y : B.cochains.Cochain} (hy : y ∈ B.cochains.grade k) :
    ∃ x ∈ A.cochains.grade k, f.total x = y := by
  have he (n : ℕ) (i : (shape m).Node) : ∃ x : A.cochains.Space n i,
      (n+(shape m).level i ≠ k → x = 0) ∧ f.cell n i x = y n i := by
    by_cases hp : n+(shape m).level i = k
    · obtain ⟨x,hx⟩ := h.onto n i (y n i)
      exact ⟨x,fun hn => (hn hp).elim,hx⟩
    exact ⟨0,fun _ => rfl,(map_zero _).trans (hy _ _ hp).symm⟩
  choose z hz hw using he
  exact ⟨z,hz,funext fun n => funext fun i => hw n i⟩

include h in
theorem lift_cycle : Function.Surjective (f.cycles k) := by
  intro z
  obtain ⟨x,hx,he⟩ := h.lift z.2.1
  have hd : A.cochains.D x ∈ A.cochains.cycles (k+1) := A.cochains.complex A.cancel (k+1) ⟨x,hx,rfl⟩
  have hn : f.total (A.cochains.D x) = 0 := by rw [f.total_D,he]; exact z.2.2
  obtain ⟨y,hy,hz,hw⟩ := h.primitive hd hn
  have hc : x-y ∈ A.cochains.cycles k := ⟨Submodule.sub_mem _ hx hy,show A.cochains.D (x-y) = 0 by rw [map_sub,hw,sub_self]⟩
  refine ⟨⟨x-y,hc⟩,Subtype.ext ?_⟩
  change f.total (x-y) = z.val
  rw [map_sub,he,hz,sub_zero]

include h in
theorem boundary {x : A.cochains.Cochain} (hx : x ∈ A.cochains.cycles k) (he : f.total x ∈ B.cochains.boundaries k) :
    x ∈ A.cochains.boundaries k := by
  cases k with
  | zero => exact h.exactness he hx
  | succ k =>
    obtain ⟨y,hy,hg⟩ := he
    obtain ⟨v,hv,hh⟩ := h.lift hy
    have hp : f.total (x-A.cochains.D v) = 0 := by rw [map_sub,f.total_D,hh,hg,sub_self]
    have hq := h.exactness hp (sub_d hx hv)
    rw [← sub_add_cancel x (A.cochains.D v)]
    exact Submodule.add_mem _ hq ⟨v,hv,rfl⟩

include h in
theorem bijective (k : ℕ) : Function.Bijective (f.induced k) := by
  constructor
  · intro u v he
    obtain ⟨x,rfl⟩ := A.cochains.surj k u
    obtain ⟨y,rfl⟩ := A.cochains.surj k v
    rw [Hom.induced_class,Hom.induced_class,B.cochains.same] at he
    rw [A.cochains.same]
    refine h.boundary (Submodule.sub_mem _ x.2 y.2) ?_
    rw [map_sub]
    exact he
  intro u
  obtain ⟨v,rfl⟩ := B.cochains.surj k u
  obtain ⟨w,rfl⟩ := h.lift_cycle v
  exact ⟨_,f.induced_class k w⟩

end SharpPeriods.FormalSmooth.Columns