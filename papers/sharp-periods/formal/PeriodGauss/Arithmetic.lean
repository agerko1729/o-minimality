module

public import PeriodDescent.Nilpotence

@[expose] public section

/-!
# Arithmetic invariance under differential subquotients
-/

namespace SharpPeriods.Gauss

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Integral witnesses for an arbitrary row of the differential module
-/

section General

open SharpPeriods.Lattice Arithmetic Arithmetic.RowEquation Function Descent

variable {K : Type} [Field K] {T : Subring K} {r p k : ℕ} {Y : RowEquation K r} (h : Y.Closed T)

include h in
theorem row_multiple {a : T} (hp : p.Prime)
    (he : ((Y.restrict h).reduced p).E.op^[p] (residue T p a) = 0) (v : Fin r → T)
    (hb : ∀ c : Fin r, ∃ x ∈ T, (Y.op^(p*k)) (send T.subtype v) c = (p:K)*x) (c : Fin r) :
    ∃ x ∈ T, (Y.op^(p*k)) (a.val • send T.subtype v) c = (p:K)*x := by
  let Z := Y.restrict h
  let W := Z.reduced p
  have hz : send (residue T p) ((Z.op^(p*k)) v) = 0 := by
    have hu := (Y.inclusion h).powers (p*k) v
    funext i
    obtain ⟨x,hx,hv⟩ := hb i
    exact (residue_zero ..).mpr ⟨⟨x,hx⟩,Subtype.ext ((congrFun hu i).trans hv)⟩
  have hv : send (residue T p) ((Z.op^(p*k)) (a • v)) = 0 := by
    rw [(Z.reduction p).powers,send_smul,powers_smul hp (cast_zero T p) W he,← (Z.reduction p).powers,hz,smul_zero]
  obtain ⟨x,hx⟩ := (residue_zero T p _).mp (congrFun hv c)
  have hu := (Y.inclusion h).powers (p*k) (a • v)
  rw [send_smul] at hu
  exact ⟨x,x.2,(congrFun hu.symm c).trans (congrArg Subtype.val hx)⟩

variable {M ι : Type*} [AddCommGroup M] [Module K M] {D : Calculus K ι}
  (B : Descent.Connection D M) (F : Descent.Basis K M r) (i : ι)

theorem prime_multiple {s : Set K} (hT : s ⊆ T) (hD : MapsTo (D.diff i) T T)
    (hA : ∀ a b, B.matrix F i a b ∈ T) (hp : p.Prime) {v : M} (hv : ∀ b, F v b ∈ T)
    (hb : ∀ c, ∃ x ∈ T, F ((B.op i)^[p*k] v) c = (p:K)*x) {u : K} (hu : Detects D s u) (c : Fin r) :
    ∃ x ∈ T, F ((B.op i)^[p*k] (u • v)) c = (p:K)*x := by
  let Y := ofField D (B.matrix F) i
  have hY : Y.Closed T := ⟨hD,hA⟩
  obtain ⟨hu',_⟩ := hu T hT
  let a : T := ⟨u,hu'⟩
  have he := Detects.prime hT hD (x := a) hu hp
  simp only [B.eqn,map_smul] at hb ⊢
  exact row_multiple (a := a) hY hp he (fun b => ⟨F v b,hv b⟩) hb c

theorem iterate_add {V : Type*} [AddCommGroup V] (f : V →+ V) (m : ℕ) (x y : V) :
    f^[m] (x+y) = f^[m] x + f^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',ih,map_add,iterate_succ_apply',iterate_succ_apply']

theorem iterate_nsmul {V : Type*} [AddCommGroup V] (f : V →+ V) (m p : ℕ) (x : V) :
    f^[m] (p • x) = p • f^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',ih,map_nsmul,iterate_succ_apply']

end General

/-!
## Divisibility bounds on spans of cohomology classes
-/

section Bound

open SharpPeriods.Lattice Arithmetic Function Descent Horizontal.Principal
open scoped Classical

variable {K : Type} {M : Type*} [Field K] {n r d : ℕ} [AddCommGroup M] [Module K M]
  {D : Calculus K (Fin n)} (B : Descent.Connection D M) (F : Descent.Basis K M r)
  (m : ℕ → Fin n → ℕ)

def Bound (T : Subring K) (v : M) := ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i j, ∃ y ∈ T,
  F ((B.op i)^[p*m p i] v) j = (p:K)*y

def Bounded (v : M) := ∃ T : Subring K, Generated T ∧ Bound B F m T v

theorem combine_rings {ι : Type*} [Finite ι] {S : ι → Subring K} (h : ∀ i, Generated (S i)) :
    ∃ T : Subring K, Generated T ∧ ∀ i, S i ≤ T := by
  choose s hs using h
  let U := ⋃ i, (s i : Set K)
  exact ⟨Subring.closure U,Generated.of_finite (finite_iUnion fun i => (s i).finite_toSet),
    fun i => (hs i) ▸ Subring.closure_mono (subset_iUnion (fun j => (s j : Set K)) i)⟩

variable {B F m} {u v : M} {S T : Subring K}

theorem Bound.mono (h : Bound B F m S v) (he : S ≤ T) : Bound B F m T v := by
  filter_upwards [h] with p hg hp i j
  obtain ⟨a,ha,hu⟩ := hg hp i j
  exact ⟨a,he ha,hu⟩

theorem Bounded.zero : Bounded B F m 0 := by
  refine ⟨_,Generated.of_finite (finite_empty (α := K)),Eventually.of_forall fun p _ i j => ?_⟩
  refine ⟨0,Subring.zero_mem _,?_⟩
  rw [iterate_fixed (map_zero _) _,map_zero,Pi.zero_apply,mul_zero]

theorem Bounded.add (hu : Bounded B F m u) (hv : Bounded B F m v) : Bounded B F m (u+v) := by
  obtain ⟨_,⟨s,rfl⟩,hu⟩ := hu
  obtain ⟨_,⟨t,rfl⟩,hv⟩ := hv
  let T := Subring.closure ((s : Set K) ∪ (t : Set K))
  have h₁ : Bound B F m T u := hu.mono (Subring.closure_mono subset_union_left)
  have h₂ : Bound B F m T v := hv.mono (Subring.closure_mono subset_union_right)
  refine ⟨T,Generated.of_finite (s.finite_toSet.union t.finite_toSet),?_⟩
  filter_upwards [h₁,h₂] with p h₁ h₂ hp i j
  obtain ⟨a,ha,he⟩ := h₁ hp i j
  obtain ⟨b,hb,ht⟩ := h₂ hp i j
  exact ⟨a+b,T.add_mem ha hb,by rw [iterate_add,map_add,Pi.add_apply,he,ht,mul_add]⟩

variable [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d) (h : Extends D ordinary)

include E h in
theorem Bounded.smul (hv : Bounded B F m v) (a : K) : Bounded B F m (a • v) := by
  obtain ⟨_,⟨s,rfl⟩,hv⟩ := hv
  obtain ⟨w,hw,hd⟩ := extension_detected E h a
  let A := range (fun q : Fin n × Fin r × Fin r => B.matrix F q.1 q.2.1 q.2.2)
  obtain ⟨T,ht,hT,hm⟩ := stable_extension E h ((s : Set K) ∪ w ∪ A ∪ range (F v))
    (((s.finite_toSet.union hw).union (finite_range _)).union (finite_range _))
  have hs : Subring.closure (s : Set K) ≤ T := Subring.closure_le.mpr fun _ hx => hm (.inl (.inl (.inl hx)))
  have hw' : w ⊆ T := fun _ hx => hm (.inl (.inl (.inr hx)))
  have hA (i k j) : B.matrix F i k j ∈ T := hm (.inl (.inr ⟨(i,k,j),rfl⟩))
  have hi (j) : F v j ∈ T := hm (.inr ⟨j,rfl⟩)
  refine ⟨T,ht,?_⟩
  filter_upwards [hv.mono hs] with p h' hp i j
  exact prime_multiple B F i hw' (hT i) (hA i) hp hi (h' hp i) hd j

variable (B F m)

def bounds : Submodule K M where
  carrier := {v | Bounded B F m v}
  zero_mem' := Bounded.zero
  add_mem' := Bounded.add
  smul_mem' a _ hv := Bounded.smul E h hv a

end Bound

/-!
## Nilpotence on an arbitrary generating family
-/

section Span

open SharpPeriods.Lattice Arithmetic Function Descent Horizontal.Principal
open scoped Classical

variable {K : Type} {M : Type*} [Field K] {n r d : ℕ} [AddCommGroup M] [Module K M] {D : Calculus K (Fin n)}
  {B : Descent.Connection D M} {F : Descent.Basis K M r} {m : ℕ → Fin n → ℕ}

theorem arithmetic_basis (h : ∀ a, Bounded B F m (vec F a)) : B.Arithmetic F := by
  choose T hT hv using h
  obtain ⟨S,hS,hs⟩ := combine_rings hT
  have ht := eventually_all.mpr (fun a => (hv a).mono (hs a))
  refine ⟨S,hS,?_⟩
  filter_upwards [ht] with p hp hq i
  exact ⟨m p i,fun a b => hp a hq i b⟩

theorem bounds_of_arithmetic (h : B.Arithmetic F) : ∃ m, ∀ a, Bounded B F m (vec F a) := by
  obtain ⟨S,hS,ht⟩ := h
  let P (p : ℕ) (i : Fin n) (k : ℕ) := ∀ a b, ∃ x ∈ S, F ((B.op i)^[p*k] (vec F a)) b = (p:K)*x
  let m := fun p i => if h : ∃ k, P p i k then h.choose else 0
  refine ⟨m,fun a => ⟨S,hS,?_⟩⟩
  filter_upwards [ht] with p hp hq i b
  have hy : ∃ k, P p i k := hp hq i
  simp only [m,dite_eq_left hy]
  exact hy.choose_spec a b

variable [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d) (h : Extends D ordinary)

include E h in
theorem arithmetic_span {S : Set M} (hs : ⊤ ≤ Submodule.span K S) (hv : ∀ x ∈ S, Bounded B F m x) : B.Arithmetic F := by
  have h' : Submodule.span K S ≤ bounds B F m E h := Submodule.span_le.mpr hv
  exact arithmetic_basis (fun _ => h' (hs Submodule.mem_top))

include E h in
theorem arithmetic_all (ha : B.Arithmetic F) : ∃ m, ∀ x, Bounded B F m x := by
  obtain ⟨m,hm⟩ := bounds_of_arithmetic ha
  refine ⟨m,fun x => ?_⟩
  rw [expand F x]
  let U := bounds B F m E h
  exact U.sum_mem fun i _ => U.smul_mem _ (hm i)

end Span

/-!
## Arithmetic invariance under differential subquotients
-/

section Morph

open SharpPeriods.Lattice Arithmetic Function Descent Horizontal.Principal
open scoped Classical

variable {K : Type} {M N : Type*} [Field K] {n r s d : ℕ} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {D : Calculus K (Fin n)} (B : Descent.Connection D M) (C : Descent.Connection D N)

/-- A quotient of a horizontal subspace. The map is extended
linearly to the ambient space, without a compatibility condition
outside the subspace. -/
structure Subquotient where
  source : Submodule K M
  map : M →ₗ[K] N
  onto : ∀ y, ∃ x ∈ source, map x = y
  stable : ∀ i, MapsTo (B.op i) source source
  rule : ∀ i x, x ∈ source → map (B.op i x) = C.op i (map x)

namespace Subquotient

variable {B C} (T : Subquotient B C) (F : Descent.Basis K M r) (G : Descent.Basis K N s)

theorem iterates {x : M} (hx : x ∈ T.source) (i : Fin n) (k : ℕ) :
    T.map ((B.op i)^[k] x) = (C.op i)^[k] (T.map x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',T.rule i _ ((T.stable i).iterate k hx),ih,iterate_succ_apply']

theorem bounded {m : ℕ → Fin n → ℕ} {x : M} (hx : x ∈ T.source) (h : Bounded B F m x) :
    Bounded C G m (T.map x) := by
  obtain ⟨_,⟨s,rfl⟩,h⟩ := h
  let A := range (fun q : Fin r × Fin _ => G (T.map (vec F q.1)) q.2)
  let S := Subring.closure ((s : Set K) ∪ A)
  have hS : Subring.closure (s : Set K) ≤ S := Subring.closure_mono subset_union_left
  have hA (b j) : G (T.map (vec F b)) j ∈ S := Subring.subset_closure (.inr ⟨(b,j),rfl⟩)
  refine ⟨S,Generated.of_finite (s.finite_toSet.union (finite_range _)),?_⟩
  filter_upwards [h] with p h' hp i j
  choose y hy he using h' hp i
  refine ⟨∑ b, y b * G (T.map (vec F b)) j,S.sum_mem (fun b _ => S.mul_mem (hS (hy b)) (hA b j)),?_⟩
  rw [← T.iterates hx,expand F ((B.op i)^[p*m p i] x)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,he,mul_assoc]

variable [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d) (h : Extends D ordinary)

include T E h in
theorem arithmetic (ha : B.Arithmetic F) : C.Arithmetic G := by
  obtain ⟨m,hm⟩ := arithmetic_all E h ha
  apply arithmetic_basis (m := m)
  intro a
  obtain ⟨x,hx,he⟩ := T.onto (vec G a)
  rw [← he]
  exact T.bounded F G hx (hm x)

end Subquotient

variable [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d) (h : Extends D ordinary)

include E h in
theorem change_basis (F : Descent.Basis K M r) (G : Descent.Basis K M s) (ha : B.Arithmetic F) : B.Arithmetic G :=
  (Subquotient.mk ⊤ LinearMap.id (fun x => ⟨x,Submodule.mem_top,rfl⟩) (fun _ _ _ => Submodule.mem_top)
    (fun _ _ _ => rfl) : Subquotient B B).arithmetic F G E h ha

end Morph

end
end SharpPeriods.Gauss
