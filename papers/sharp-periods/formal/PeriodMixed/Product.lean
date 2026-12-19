module

public import PeriodMixed.Pair

@[expose] public section

/-!
# Global nilpotence for generated products and separated pairings
-/

namespace SharpPeriods.Mixed

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Integral spanning by horizontal products
-/

section Span

open Descent SharpPeriods.Lattice Function

variable {K L M N : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {n r s t : ℕ} {D : Calculus K (Fin n)}
  {A : Connection D L} {B : Connection D M} {C : Connection D N}
  (T : Pair A B C) (E : Descent.Basis K L r) (F : Descent.Basis K M s) (G : Descent.Basis K N t)
  {S : Subring K} (h : Spread.Supports D S) (hc : Mixed.Integral C G S) (i : Fin n) {p : ℕ} (hp : p.Prime) (k : ℕ)

def killed : Submodule S N where
  carrier := {z | z ∈ lattice G S ∧ (C.op i)^[p*k] z ∈ multiple S p (lattice G S)}
  zero_mem' := ⟨(lattice G S).zero_mem,by rw [iterate_fixed (map_zero _)]; exact (multiple S p _).zero_mem⟩
  add_mem' hz hw := ⟨(lattice G S).add_mem hz.1 hw.1,by rw [Gauss.iterate_add]; exact (multiple S p _).add_mem hz.2 hw.2⟩
  smul_mem' a x hx := ⟨(lattice G S).smul_mem a hx.1,(coordinates G S _ _).mpr (fun j =>
    Gauss.prime_multiple C G i Subset.rfl (h.stable i) (hc i) hp hx.1 ((coordinates G S _ _).mp hx.2)
      (detects h a.prop) j)⟩

namespace Pair

def products (S : Subring K) : Set N :=
  {z | ∃ x ∈ lattice E S, ∃ y ∈ lattice F S, T.map x y = z}

def span (S : Subring K) := Submodule.span S (T.products E F S)

theorem reaches {z : N} (hz : z ∈ Submodule.span K (range (fun w : L × M => T.map w.1 w.2))) :
    ∀ᶠ (S : Subring K) in Spread.large K, z ∈ T.span E F S := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hz
    filter_upwards [finite_vector E x,finite_vector F y] with S hx hy
    exact Submodule.subset_span ⟨x,hx,y,hy,rfl⟩
  | zero => exact Eventually.of_forall fun S => (T.span E F S).zero_mem
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with S hx' hy'
    exact (T.span E F S).add_mem hx' hy'
  | smul a x _ hx =>
    filter_upwards [hx,Spread.include_elem a] with S hx' ha
    exact (T.span E F S).smul_mem ⟨a,ha⟩ hx'

theorem spans (hg : T.Generates) : ∀ᶠ S in Spread.large K, lattice G S ≤ T.span E F S := by
  filter_upwards [eventually_all.mpr (fun j => T.reaches E F (hg (Submodule.mem_top : vec G j ∈ ⊤)))] with S hs z hz
  rw [expand G z]
  exact (T.span E F S).sum_mem fun j _ => (T.span E F S).smul_mem ⟨_,hz j⟩ (hs j)

end Pair

end Span

/-!
## Detecting divisibility by nondegenerate pairings
-/

section Inject

open Descent SharpPeriods.Lattice Function

namespace Pair

variable {K L M N : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {n r s t : ℕ} {D : Calculus K (Fin n)}
  {A : Connection D L} {B : Connection D M} {C : Connection D N}
  (T : Pair A B C) (E : Descent.Basis K L r) (F : Descent.Basis K M s) (G : Descent.Basis K N t)

def values : M →ₗ[K] (Fin r → N) := LinearMap.pi fun j => T.map (vec E j)

theorem injective (hg : T.Separates) : Function.Injective (T.values E) := by
  intro x y he
  apply hg
  refine LinearMap.ext fun z => ?_
  rw [expand E z,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul]
  exact congrArg (E z j • ·) (congrFun he j)

theorem reconstruct (hg : T.Separates) : ∃ f : Fin r → N →ₗ[K] M, ∀ y : M,
    y = ∑ j, f j (T.map (vec E j) y) := by
  obtain ⟨g,hg⟩ := (T.values E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (T.injective E hg))
  refine ⟨fun j => g.comp (LinearMap.single K (fun _ : Fin r => N) j),fun y => ?_⟩
  change y = ∑ j, g (Pi.single j (T.values E y j))
  rw [← map_sum]
  have he : (∑ j, Pi.single j (T.values E y j)) = T.values E y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact (DFunLike.congr_fun hg y).symm

theorem separates (hg : T.Separates) : ∀ᶠ S in Spread.large K, ∀ (p : ℕ) (y : M),
    (∀ j, T.map (vec E j) y ∈ multiple S p (lattice G S)) → y ∈ multiple S p (lattice F S) := by
  obtain ⟨f,hf⟩ := T.reconstruct E hg
  filter_upwards [eventually_all.mpr (fun j => maps_lattice G F (f j))] with S hs p y hy
  rw [hf y]
  exact (multiple S p _).sum_mem fun j _ => maps_multiple p (f j).toAddMonoidHom (hs j) (hy j)

end Pair

end Inject

/-!
## Global nilpotence for generated products and separated pairings
-/

section Functor

open Descent SharpPeriods.Lattice Function Horizontal.Principal

namespace Pair

variable {K L M N : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {n r s t d : ℕ} {D : Calculus K (Fin n)}
  {A : Connection D L} {B : Connection D M} {C : Connection D N}
  (T : Pair A B C) (E : Descent.Basis K L r) (F : Descent.Basis K M s) (G : Descent.Basis K N t)

theorem generated_nilpotent (h : T.Generates) : ∀ᶠ S in Spread.large K, Spread.Supports D S → ∀ p : ℕ, p.Prime →
    ∀ i, Nilpotent A E S p i → Nilpotent B F S p i → Nilpotent C G S p i := by
  filter_upwards [T.integral E F G,T.spans E F G h,Mixed.integral A E,Mixed.integral B F,Mixed.integral C G]
    with S hr ht ha hb hc hs p hp i hA hB
  obtain ⟨k,hk⟩ := hA
  obtain ⟨l,hl⟩ := hB
  have he : T.span E F S ≤ killed G hs hc i hp (k+l) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨hr _ hx _ hy,?_⟩
    rw [mul_add]
    exact product hr (preserves A E hs ha i) (preserves B F hs hb i) (preserves C G hs hc i)
      _ _ hx hy (hk hx) (hl hy)
  exact ⟨k+l,fun _ hx => (he (ht hx)).2⟩

theorem separated_nilpotent (h : T.Separates) : ∀ᶠ S in Spread.large K, Spread.Supports D S → ∀ p i,
    Nilpotent A E S p i → Nilpotent C G S p i → Nilpotent B F S p i := by
  filter_upwards [T.integral E F G,T.separates E F G h,Mixed.integral A E,Mixed.integral B F,Mixed.integral C G]
    with S hr ht ha hb hc hs p i hA hC
  obtain ⟨k,hk⟩ := hA
  obtain ⟨l,hl⟩ := hC
  refine ⟨k+l,fun x hx => ht p _ (fun j => ?_)⟩
  exact pairing hr (preserves A E hs ha i) (preserves B F hs hb i) (preserves C G hs hc i)
    hl (p*(k+l)) (p*k) 0 (by rw [mul_add,zero_add]) (basic E S j) hx (hk (basic E S j))

variable [Algebra (FunctionField n) K] (H : Descent.Basis (FunctionField n) K d) (h : Extends D ordinary)

include H h in
theorem generated (hg : T.Generates) (ha : A.Arithmetic E) (hb : B.Arithmetic F) : C.Arithmetic G := by
  obtain ⟨S,hS,hw,hA,hB⟩ := Spread.exists_support H h
    ((T.generated_nilpotent E F G hg).and ((on_lattice A E ha).and (on_lattice B F hb)))
  apply of_lattice C G hS
  filter_upwards [hA hS,hB hS] with p h₁ h₂ hp i
  exact hw hS p hp i (h₁ hp i) (h₂ hp i)

include H h in
theorem separated (hg : T.Separates) (ha : A.Arithmetic E) (hc : C.Arithmetic G) : B.Arithmetic F := by
  obtain ⟨S,hS,hw,hA,hC⟩ := Spread.exists_support H h
    ((T.separated_nilpotent E F G hg).and ((on_lattice A E ha).and (on_lattice C G hc)))
  apply of_lattice B F hS
  filter_upwards [hA hS,hC hS] with p h₁ h₂ hp i
  exact hw hS p i (h₁ hp i) (h₂ hp i)

end Pair

end Functor

end
end SharpPeriods.Mixed
