module

public import PeriodSpread.Theorem

@[expose] public section

/-!
# Uniform reductions on all vectors of a common supporting lattice
-/

namespace SharpPeriods.Mixed

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Coordinate lattices and divisibility of rows
-/

section Lattice

open Descent SharpPeriods.Lattice

variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r s : ℕ} (F : Descent.Basis K M r) (G : Descent.Basis K N s) (S : Subring K)

def lattice : Submodule S M where
  carrier := {v | ∀ i, F v i ∈ S}
  zero_mem' i := by rw [map_zero]; exact S.zero_mem
  add_mem' hx hy i := by rw [map_add]; exact S.add_mem (hx i) (hy i)
  smul_mem' a x hx i := by
    change F ((a:K) • x) i ∈ S
    rw [map_smul]; exact S.mul_mem a.2 (hx i)

def multiple (p : ℕ) (U : Submodule S M) : Submodule S M := U.map (p • LinearMap.id)

theorem mem_multiple (p : ℕ) (U : Submodule S M) (x : M) :
    x ∈ multiple S p U ↔ ∃ y ∈ U, p • y = x := Iff.rfl

theorem coordinates (p : ℕ) (x : M) :
    x ∈ multiple S p (lattice F S) ↔ ∀ i, ∃ a ∈ S, F x i = (p : K) * a := by
  rw [mem_multiple]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    exact ⟨_,hy i,by rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul]⟩
  · intro h
    choose a ha he using h
    refine ⟨F.symm a,?_,F.injective ?_⟩
    · intro i; rw [F.apply_symm_apply]; exact ha i
    · funext i; rw [map_nsmul,F.apply_symm_apply,Pi.smul_apply,nsmul_eq_mul,he]

theorem basic (i : Fin r) : vec F i ∈ lattice F S := by
  intro j; rw [vec,F.apply_symm_apply,Pi.single_apply]
  split
  · exact S.one_mem
  · exact S.zero_mem

variable {S}

theorem maps_multiple (p : ℕ) {U : Submodule S M} {V : Submodule S N} (f : M →+ N) (h : MapsTo f U V) :
    MapsTo f (multiple S p U) (multiple S p V) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f x,h hx,(map_nsmul f p x).symm⟩

theorem finite_vector (x : M) : ∀ᶠ S in Spread.large K, x ∈ lattice F S :=
  eventually_all.mpr fun i => Spread.include_elem (F x i)

theorem maps_lattice (f : M →ₗ[K] N) : ∀ᶠ S in Spread.large K, MapsTo f (lattice F S) (lattice G S) := by
  filter_upwards [eventually_all.mpr (fun i => finite_vector G (f (vec F i)))] with S hs x hx
  rw [expand F x,map_sum]
  refine (lattice G S).sum_mem fun i _ => ?_
  rw [map_smul]
  exact (lattice G S).smul_mem ⟨_,hx i⟩ (hs i)

theorem detects {n : ℕ} {D : Calculus K (Fin n)} (h : Spread.Supports D S) {a : K} (ha : a ∈ S) :
    Detects D (S : Set K) a := by
  intro T hT
  refine ⟨hT ha,fun R _ g U hu => ?_⟩
  exact (Spread.fixed_iff T g U ⟨a,hT ha⟩).mp (h.detects T hT R g U hu ha)

end Lattice

/-!
## Uniform reductions on all vectors of a common supporting lattice
-/

section Nil

open Descent SharpPeriods.Lattice Function

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n r : ℕ}
  {D : Calculus K (Fin n)} (B : Connection D M) (F : Descent.Basis K M r) (S : Subring K)

def Integral := ∀ i j, B.op i (vec F j) ∈ lattice F S

theorem integral : ∀ᶠ S in Spread.large K, Integral B F S :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => finite_vector F (B.op i (vec F j))

def Nilpotent (p : ℕ) (i : Fin n) := ∃ k : ℕ, MapsTo (B.op i)^[p*k] (lattice F S) (multiple S p (lattice F S))

variable {S} (hs : Spread.Supports D S) (hb : Integral B F S)

include hs hb in
theorem preserves (i : Fin n) : MapsTo (B.op i) (lattice F S) (lattice F S) := by
  intro x hx
  rw [expand F x,map_sum]
  refine (lattice F S).sum_mem fun j _ => ?_
  rw [B.product]
  exact (lattice F S).add_mem ((lattice F S).smul_mem ⟨_,hs.stable i (hx j)⟩ (basic F S j))
    ((lattice F S).smul_mem ⟨_,hx j⟩ (hb i j))

include hs hb in
theorem on_vectors (i : Fin n) {p k : ℕ} (hp : p.Prime)
    (h : ∀ a b, ∃ z ∈ S, F ((B.op i)^[p*k] (vec F a)) b = (p:K)*z) :
    MapsTo (B.op i)^[p*k] (lattice F S) (multiple S p (lattice F S)) := by
  intro x hx
  rw [expand F x]
  let U := multiple S p (lattice F S)
  have ht (j : Fin r) : (B.op i)^[p*k] (F x j • vec F j) ∈ U :=
    (coordinates F S _ _).mpr (fun b => Gauss.prime_multiple B F i Subset.rfl (hs.stable i) (hb i) hp
      (basic F S j) (h j) (detects hs (hx j)) b)
  suffices ∀ s : Finset (Fin r), (B.op i)^[p*k] (∑ j ∈ s, F x j • vec F j) ∈ U from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,iterate_fixed (map_zero _)]; exact U.zero_mem
  | insert j _ hj ih => rw [Finset.sum_insert hj,Gauss.iterate_add]; exact U.add_mem (ht j) ih

theorem on_lattice (h : B.Arithmetic F) : ∀ᶠ S in Spread.large K, Spread.Supports D S →
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i, Nilpotent B F S p i := by
  obtain ⟨_,⟨s,rfl⟩,hh⟩ := h
  filter_upwards [integral B F,Spread.includes s.finite_toSet] with S hB hS hs
  filter_upwards [hh] with p ht hp i
  obtain ⟨k,hk⟩ := ht hp i
  refine ⟨k,on_vectors B F hs hB i hp (fun a b => ?_)⟩
  obtain ⟨x,hx,he⟩ := hk a b
  exact ⟨x,Subring.closure_le.mpr hS hx,he⟩

include hs in
theorem of_lattice (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i, Nilpotent B F S p i) : B.Arithmetic F := by
  refine ⟨S,hs.generated,?_⟩
  filter_upwards [h] with p he hp i
  obtain ⟨k,hk⟩ := he hp i
  exact ⟨k,fun a => (coordinates F S _ _).mp (hk (basic F S a))⟩

end Nil

end
end SharpPeriods.Mixed
