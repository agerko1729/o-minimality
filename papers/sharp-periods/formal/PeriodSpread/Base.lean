module

public import PeriodCartan.Theorem

@[expose] public section

/-!
# Rings of definition over algebraic function fields
-/

namespace SharpPeriods.Spread

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Finitely generated rings detected by elementary coordinates
-/

section Detect

open SharpPeriods.Lattice Descent

variable {K R : Type} [Field K] [CommRing R] {H : Type} (D : Calculus K H)
  (T : Subring K) (f : T →+* R) (A : RingDerivative R)

def fixed : Subring K := (A.fixed.comap f).map T.subtype

theorem fixed_iff (x : T) : (x:K) ∈ fixed T f A ↔ A.op (f x) = 0 := by
  refine ⟨fun ⟨y,hy,he⟩ => ?_,fun h => ⟨x,h,rfl⟩⟩
  have h : y = x := Subtype.ext he
  rwa [h] at hy

theorem fixed_inverse {x y : K} (hx : x ∈ fixed T f A) (hy : y ∈ T) (he : x*y = 1) :
    y ∈ fixed T f A := by
  obtain ⟨x,hx,rfl⟩ := hx
  refine (fixed_iff T f A ⟨y,hy⟩).mpr (A.fixed_inv hx ?_)
  rw [← map_mul,show x * ⟨y,hy⟩ = 1 from Subtype.ext he,map_one]

def Detected (S : Subring K) :=
  ∀ (U : Subring K), S ≤ U → ∀ (Z : Type) [CommRing Z] (g : U →+* Z) (E : RingDerivative Z),
    (∀ a : U, Elementary D a → E.op (g a) = 0) → S ≤ fixed U g E

abbrev Stable := Nil.Generate.Stable D

structure Supports (S : Subring K) : Prop where
  generated : Arithmetic.Generated S
  stable : Stable D S
  detects : Detected D S

variable {D T} {S V : Subring K}

theorem Supports.ordinary (h : Supports D S) (i : H) : Cartan.OrdinaryTest (restricted (h.stable i)) := by
  intro Z _ g E ht a
  refine (fixed_iff S g E a).mp (h.detects S le_rfl _ g E ?_ a.2)
  exact fun b hb => ht b (Subtype.ext (hb i))

theorem Supports.join (h : Supports D S) (k : Supports D V) : Supports D (S ⊔ V) := by
  classical
  obtain ⟨s,rfl⟩ := h.generated
  obtain ⟨t,rfl⟩ := k.generated
  have he : Subring.closure ((↑(s ∪ t)) : Set K) = Subring.closure (↑s : Set K) ⊔ Subring.closure (↑t : Set K) := by
    rw [Finset.coe_union,Subring.closure_union]
  refine ⟨⟨s ∪ t,he⟩,?_,?_⟩
  · rw [← he]
    refine Nil.Generate.closure D _ fun i x hx => ?_
    change D.diff i x ∈ Subring.closure (↑(s ∪ t) : Set K)
    rw [he]
    rcases Finset.mem_union.mp hx with a | b
    · exact (show Subring.closure (↑s : Set K) ≤ _ from le_sup_left) (h.stable i (Subring.subset_closure a))
    · exact (show Subring.closure (↑t : Set K) ≤ _ from le_sup_right) (k.stable i (Subring.subset_closure b))
  · exact fun U hu Z _ g E ht => sup_le (h.detects U (le_sup_left.trans hu) Z g E ht)
      (k.detects U (le_sup_right.trans hu) Z g E ht)

theorem Supports.adjoin (h : Supports D S) (X : Set K) (hx : X.Finite)
    (hd : ∀ i x, x ∈ X → D.diff i x ∈ S ⊔ Subring.closure X)
    (ht : ∀ (U : Subring K), S ⊔ Subring.closure X ≤ U → ∀ (Z : Type) [CommRing Z] (g : U →+* Z)
      (E : RingDerivative Z), (∀ a : U, Elementary D a → E.op (g a) = 0) → X ⊆ fixed U g E) :
    Supports D (S ⊔ Subring.closure X) := by
  classical
  obtain ⟨s,rfl⟩ := h.generated
  have he : Subring.closure (↑(s ∪ hx.toFinset) : Set K) = Subring.closure (↑s : Set K) ⊔ Subring.closure X := by
    rw [Finset.coe_union,hx.coe_toFinset,Subring.closure_union]
  refine ⟨⟨_,he⟩,?_,?_⟩
  · rw [← he]
    refine Nil.Generate.closure D _ fun i x hy => ?_
    change D.diff i x ∈ Subring.closure (↑(s ∪ hx.toFinset) : Set K)
    rw [he]
    rcases Finset.mem_union.mp hy with a | b
    · exact (show Subring.closure (↑s : Set K) ≤ _ from le_sup_left) (h.stable i (Subring.subset_closure a))
    · exact hd i x (hx.mem_toFinset.mp b)
  · exact fun U hu Z _ g E hf => sup_le (h.detects U (le_sup_left.trans hu) Z g E hf)
      (Subring.closure_le.mpr (ht U hu Z g E hf))

end Detect

/-!
## Extending differential coefficient rings
-/

section Reach

open SharpPeriods.Lattice Descent Horizontal.Principal
open scoped Classical

variable {K H : Type} [Field K] (D : Calculus K H)

def Reaches (x : K) := ∃ S, Supports D S ∧ x ∈ S

theorem simple {x : K} (h : ∀ i, D.diff i x = 0 ∨ D.diff i x = 1) : Reaches D x := by
  let V : Finset K := {x}
  let T := Nil.Generate.close V
  have hx : x ∈ T := Subring.subset_closure (Finset.mem_singleton_self _)
  refine ⟨T,⟨⟨V,rfl⟩,?_,?_⟩,hx⟩
  · refine Nil.Generate.closure D V fun i a ha => ?_
    rw [Finset.mem_singleton.mp ha]
    rcases h i with he | he <;> rw [he] <;> first | exact T.one_mem | exact T.zero_mem
  · intro U hU R _ f A he
    have hh : Elementary D x := by
      intro i
      rcases h i with e | e
      · rw [e,map_zero]
      · rw [e,D.one]
    exact Subring.closure_le.mpr fun a ha => Finset.mem_singleton.mp ha ▸
      (fixed_iff U f A ⟨x,hU hx⟩).mpr (he ⟨x,hU hx⟩ hh)

variable {D} {x y : K}

theorem Reaches.add (hx : Reaches D x) (hy : Reaches D y) : Reaches D (x+y) := by
  obtain ⟨S,h,hx⟩ := hx
  obtain ⟨T,g,hy⟩ := hy
  exact ⟨_,h.join g,(S⊔T).add_mem ((show S ≤ S⊔T from le_sup_left) hx) ((show T ≤ S⊔T from le_sup_right) hy)⟩

theorem Reaches.mul (hx : Reaches D x) (hy : Reaches D y) : Reaches D (x*y) := by
  obtain ⟨S,h,hx⟩ := hx
  obtain ⟨T,g,hy⟩ := hy
  exact ⟨_,h.join g,(S⊔T).mul_mem ((show S ≤ S⊔T from le_sup_left) hx) ((show T ≤ S⊔T from le_sup_right) hy)⟩

theorem Reaches.inv (hx : Reaches D x) : Reaches D x⁻¹ := by
  by_cases hz : x=0
  · simpa [hz] using hx
  obtain ⟨S,h,hx⟩ := hx
  let T := S ⊔ Subring.closure {x⁻¹}
  have hl : S ≤ T := le_sup_left
  have hr : x⁻¹ ∈ T := (show Subring.closure {x⁻¹} ≤ T from le_sup_right) (Subring.subset_closure rfl)
  refine ⟨T,h.adjoin _ (finite_singleton _) ?_ ?_,hr⟩
  · rintro i _ rfl
    have he : D.diff i x⁻¹ = -D.diff i x * (x⁻¹)^2 := by
      rw [← one_div,D.quotient i 1 x hz,D.one,zero_mul,one_mul,zero_sub,div_eq_mul_inv,one_div,inv_pow]
    rw [he]
    exact T.mul_mem (T.neg_mem (hl (h.stable i hx))) (T.pow_mem hr 2)
  · rintro U hU R _ g A ht _ rfl
    exact fixed_inverse U g A (h.detects U (hl.trans hU) _ g A ht hx) (hU hr) (mul_inv_cancel₀ hz)

theorem reached {V : Set K} (hv : V.Finite) (h : ∀ x ∈ V, Reaches D x) : ∃ S, Supports D S ∧ V ⊆ S := by
  induction V,hv using Set.Finite.induction_on with
  | empty =>
    obtain ⟨S,hS,_⟩ := simple D (x := 0) fun _ => .inl (map_zero _)
    exact ⟨S,hS,empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨S,hS,hv⟩ := ih (fun x hx => h x (mem_insert_of_mem _ hx))
    obtain ⟨T,hT,hx⟩ := h x (mem_insert ..)
    exact ⟨S⊔T,hS.join hT,insert_subset ((show T ≤ S⊔T from le_sup_right) hx)
      (hv.trans (show S ≤ S⊔T from le_sup_left))⟩

end Reach

/-!
## Rings of definition over algebraic function fields
-/

section Base

open SharpPeriods.Lattice Descent Horizontal.Principal Boxes

variable {K : Type} [Field K] {n d : ℕ} [Algebra (FunctionField n) K]
  {D : Calculus K (Fin n)} (E : Descent.Basis (FunctionField n) K d) (h : Extends D ordinary)

include h in
theorem rational (x : FunctionField n) : Reaches D (algebraMap (FunctionField n) K x) := by
  let f := algebraMap (FunctionField n) K
  have hp (p : CPoly n) : Reaches D (f (polyMap n p)) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change Reaches D (f (coefficients a))
      exact simple D (fun i => .inl (by rw [h,Nil.diff_const,map_zero]))
    | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
    | mul_X p j hp =>
      rw [map_mul,map_mul]
      have hv : Reaches D (f (Nil.pos j)) := simple D fun i => by
        rw [h,Nil.diff_pos]
        by_cases e : i = j <;> simp [e]
      exact hp.mul hv
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (CPoly n) x
  rw [map_div₀,div_eq_mul_inv]
  exact (hp a).mul (hp b).inv

include E h in
/-- Simultaneously spread out finitely many field elements,
their base derivatives, and the separability tests for a basis.
Every scalar in the resulting ring passes the ordinary test. -/
theorem base {V : Set K} (hv : V.Finite) : ∃ S, Supports D S ∧ V ⊆ S := by
  obtain ⟨A,ha,hd⟩ := detect_family (vec E) (fun j => extension_detected E h (vec E j))
  let U := V ∪ A ∪ range (fun v : Fin n × Fin d => D.diff v.1 (vec E v.2))
  have hu : U.Finite := (hv.union ha).union (finite_range _)
  let M := ⋃ i, (fun x => algebraMap (FunctionField n) K (E x i)) '' U
  have hm : M.Finite := finite_iUnion fun _ => hu.image _
  obtain ⟨S,hs,ht⟩ := reached hm (show ∀ x ∈ M, Reaches D x by
    intro x hx
    obtain ⟨i,y,_,rfl⟩ := mem_iUnion.mp hx
    exact rational h (E y i))
  let X := range (vec E)
  let T := S ⊔ Subring.closure X
  have hl : S ≤ T := le_sup_left
  have hr : Subring.closure X ≤ T := le_sup_right
  have he : U ⊆ T := by
    intro x hx
    rw [expand E x]
    refine T.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact T.mul_mem (hl (ht (mem_iUnion.mpr ⟨j,x,hx,rfl⟩))) (hr (Subring.subset_closure ⟨j,rfl⟩))
  refine ⟨T,hs.adjoin X (finite_range _) ?_ ?_,fun _ hv => he (.inl (.inl hv))⟩
  · rintro i _ ⟨j,rfl⟩
    exact he (.inr ⟨(i,j),rfl⟩)
  · rintro R hR Z _ f G hg _ ⟨j,rfl⟩
    have hi : A ⊆ R := fun _ ha => hR (he (.inl (.inr ha)))
    obtain ⟨b,hb⟩ := hd j R hi
    exact (fixed_iff R f G ⟨_,b⟩).mpr (hb _ _ _ hg)

end Base

end
end SharpPeriods.Spread
