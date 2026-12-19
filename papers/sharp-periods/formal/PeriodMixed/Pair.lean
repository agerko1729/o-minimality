module

public import PeriodMixed.Extension

@[expose] public section

/-!
# Iterating a Leibniz rule modulo a lattice multiple
-/

namespace SharpPeriods.Mixed

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Horizontal products and pairings
-/

section Pair

open Descent SharpPeriods.Lattice Function

variable {K L M N : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {n : ℕ} {D : Calculus K (Fin n)}
  (A : Connection D L) (B : Connection D M) (C : Connection D N)

structure Pair where
  map : L →ₗ[K] M →ₗ[K] N
  rule : ∀ i x y, C.op i (map x y) = map (A.op i x) y + map x (B.op i y)

namespace Pair

variable {A B C} (T : Pair A B C) {r s t : ℕ}
  (E : Descent.Basis K L r) (F : Descent.Basis K M s) (G : Descent.Basis K N t)

def flip : Pair B A C := ⟨T.map.flip,fun i x y => (T.rule i y x).trans (add_comm ..)⟩

def Generates := ⊤ ≤ Submodule.span K (range (fun z : L × M => T.map z.1 z.2))

def Separates := Function.Injective T.map.flip

def Integral (S : Subring K) := ∀ x ∈ lattice E S, ∀ y ∈ lattice F S, T.map x y ∈ lattice G S

theorem integral : ∀ᶠ S in Spread.large K, T.Integral E F G S := by
  filter_upwards [eventually_all.mpr (fun i => maps_lattice F G (T.map (vec E i)))] with S hs x hx y hy
  change T.map.flip y x ∈ _
  rw [expand E x,map_sum]
  refine (lattice G S).sum_mem fun j _ => ?_
  rw [map_smul]
  exact (lattice G S).smul_mem ⟨_,hx j⟩ (hs j hy)

theorem generates_finite [Module.Finite K L] [Module.Finite K M] (h : T.Generates) : Module.Finite K N := by
  let f := TensorProduct.lift T.map
  apply Module.Finite.of_surjective f
  rw [← LinearMap.range_eq_top]
  refine top_unique (h.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact ⟨TensorProduct.tmul K x y,rfl⟩

theorem separates_finite [Module.Finite K L] [Module.Finite K N] (h : T.Separates) : Module.Finite K M :=
  Module.Finite.of_injective T.map.flip h

variable {T E F G} {S : Subring K} (h : T.Integral E F G S)

include h in
theorem Integral.right (p : ℕ) {x : L} {y : M} (hx : x ∈ lattice E S) (hy : y ∈ multiple S p (lattice F S)) :
    T.map x y ∈ multiple S p (lattice G S) :=
  maps_multiple p (T.map x).toAddMonoidHom (h _ hx) hy

include h in
theorem Integral.left (p : ℕ) {x : L} {y : M} (hx : x ∈ multiple S p (lattice E S)) (hy : y ∈ lattice F S) :
    T.map x y ∈ multiple S p (lattice G S) :=
  maps_multiple p (T.map.flip y).toAddMonoidHom (fun _ hz => h _ hz _ hy) hx

end Pair

end Pair

/-!
## Iterating a Leibniz rule modulo a lattice multiple
-/

section Powers

open Descent SharpPeriods.Lattice Function

namespace Pair

variable {K L M N : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {n r s t : ℕ} {D : Calculus K (Fin n)}
  {A : Connection D L} {B : Connection D M} {C : Connection D N}
  {T : Pair A B C} {E : Descent.Basis K L r} {F : Descent.Basis K M s} {G : Descent.Basis K N t}
  {S : Subring K} (h : T.Integral E F G S) {i : Fin n}
  (ha : MapsTo (A.op i) (lattice E S) (lattice E S))
  (hb : MapsTo (B.op i) (lattice F S) (lattice F S))
  (hc : MapsTo (C.op i) (lattice G S) (lattice G S)) {p : ℕ}

include h ha hb hc in
theorem product (k l : ℕ) {x : L} {y : M} (hx : x ∈ lattice E S) (hy : y ∈ lattice F S)
    (hk : (A.op i)^[k] x ∈ multiple S p (lattice E S)) (hl : (B.op i)^[l] y ∈ multiple S p (lattice F S)) :
    (C.op i)^[k+l] (T.map x y) ∈ multiple S p (lattice G S) := by
  induction k generalizing x y l with
  | zero => exact ((maps_multiple p _ hc).iterate _) (h.left p hk hy)
  | succ k ih =>
    induction l generalizing y with
    | zero => exact ((maps_multiple p _ hc).iterate _) (h.right p hx hl)
    | succ l ih' =>
      rw [Nat.add_succ,iterate_succ_apply,T.rule,Gauss.iterate_add]
      refine (multiple S p _).add_mem ?_ (ih' (hb hy) hl)
      rw [Nat.succ_add,← Nat.add_succ]
      exact ih _ (ha hx) hy hk hl

theorem iterate_sub (f : N →+ N) (k : ℕ) (x y : N) : f^[k] (x-y) = f^[k] x - f^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply',ih,map_sub]

include h ha hb hc in
theorem pairing {c : ℕ} (hq : MapsTo (C.op i)^[c] (lattice G S) (multiple S p (lattice G S)))
    (l a b : ℕ) (he : a+c ≤ b+l) {x : L} {y : M} (hx : x ∈ lattice E S) (hy : y ∈ lattice F S)
    (hk : (A.op i)^[a] x ∈ multiple S p (lattice E S)) :
    (C.op i)^[b] (T.map x ((B.op i)^[l] y)) ∈ multiple S p (lattice G S) := by
  induction l generalizing a b x with
  | zero =>
    rw [show b = c+(b-c) by omega,iterate_add_apply]
    exact hq ((hc.iterate _) (h _ hx _ hy))
  | succ l ih =>
    cases a with
    | zero => exact ((maps_multiple p _ hc).iterate _) (h.left p hk ((hb.iterate _) hy))
    | succ a =>
      have ht (z) : T.map x (B.op i z) = C.op i (T.map x z) - T.map (A.op i x) z := by
        rw [T.rule,add_sub_cancel_left]
      rw [iterate_succ_apply',ht,iterate_sub]
      exact (multiple S p _).sub_mem (ih (a+1) (b+1) (by omega) hx hk)
        (ih a b (by omega) (ha hx) hk)

end Pair

end Powers

end
end SharpPeriods.Mixed
