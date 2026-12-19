module

public import PeriodMixed.Lattice

@[expose] public section

/-!
# Preservation of arithmetic nilpotence in an exact sequence
-/

namespace SharpPeriods.Mixed

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Horizontal maps and exactness at the middle term
-/

section Sequence

open Descent SharpPeriods.Lattice Function

variable {K L M N : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {n : ℕ} {D : Calculus K (Fin n)}
  (A : Connection D L) (B : Connection D M) (C : Connection D N)

structure Hom where
  map : L →ₗ[K] M
  rule : ∀ i, Semiconj map (A.op i) (B.op i)

theorem Hom.iterate {A : Connection D L} {B : Connection D M} (f : Hom A B) (i : Fin n) (k : ℕ) (x : L) :
    f.map ((A.op i)^[k] x) = (B.op i)^[k] (f.map x) := (f.rule i).iterate_right k x

/-- Left and right maps can be restrictions of a long exact
sequence. Only exactness at the middle term is needed. -/
structure Sequence where
  left : Hom A B
  right : Hom B C
  le : right.map.ker ≤ left.map.range

theorem partial_inverse (f : L →ₗ[K] M) : ∃ g : M →ₗ[K] L, ∀ x ∈ f.range, f (g x) = x := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  obtain ⟨t,ht⟩ := g.exists_extend
  refine ⟨t,fun x hx => ?_⟩
  have he : t x = g ⟨x,hx⟩ := DFunLike.congr_fun ht ⟨x,hx⟩
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hg ⟨x,hx⟩)

namespace Sequence

variable {A B C} (T : Sequence A B C)

theorem split : ∃ (f : M →ₗ[K] L) (g : N →ₗ[K] M), ∀ x, x = T.left.map (f x) + g (T.right.map x) := by
  obtain ⟨q,hq⟩ := partial_inverse T.left.map
  obtain ⟨g,hg⟩ := partial_inverse T.right.map
  refine ⟨q.comp (LinearMap.id - g.comp T.right.map),g,fun x => ?_⟩
  change x = T.left.map (q (x - g (T.right.map x))) + g (T.right.map x)
  have he : x - g (T.right.map x) ∈ T.right.map.ker := by
    rw [LinearMap.mem_ker,map_sub,hg _ ⟨x,rfl⟩,sub_self]
  rw [hq _ (T.le he),sub_add_cancel]

include T in
theorem finite [Module.Finite K L] [Module.Finite K N] : Module.Finite K M := by
  obtain ⟨f,g,hg⟩ := T.split
  exact Module.Finite.of_surjective (T.left.map.coprod g) fun x => ⟨(f x,T.right.map x),(hg x).symm⟩

end Sequence

end Sequence

/-!
## Preservation of arithmetic nilpotence in an exact sequence
-/

section Exact

open Descent SharpPeriods.Lattice Function Horizontal.Principal

namespace Sequence

variable {K L M N : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {n r s t d : ℕ} {D : Calculus K (Fin n)}
  {A : Connection D L} {B : Connection D M} {C : Connection D N}
  (T : Sequence A B C) (E : Descent.Basis K L r) (F : Descent.Basis K M s) (G : Descent.Basis K N t)

include T in
theorem nilpotent : ∀ᶠ S in Spread.large K, Spread.Supports D S → ∀ p i,
    Nilpotent A E S p i → Nilpotent C G S p i → Nilpotent B F S p i := by
  obtain ⟨f,g,hg⟩ := T.split
  filter_upwards [integral B F,maps_lattice E F T.left.map,maps_lattice F G T.right.map,
    maps_lattice F E f,maps_lattice G F g] with S hs hl hr hu hv hm p i hA hC
  obtain ⟨k,hk⟩ := hA
  obtain ⟨j,hj⟩ := hC
  refine ⟨k+j,fun x hx => ?_⟩
  rw [mul_add,iterate_add_apply]
  let y := (B.op i)^[p*j] x
  have hy : y ∈ lattice F S := ((preserves B F hm hs i).iterate _) hx
  have hz : T.right.map y ∈ multiple S p (lattice G S) := by
    rw [show T.right.map y = _ from T.right.iterate i (p*j) x]
    exact hj (hr hx)
  change (B.op i)^[p*k] y ∈ multiple S p (lattice F S)
  rw [hg y,Gauss.iterate_add,← T.left.iterate]
  refine (multiple S p _).add_mem (maps_multiple p T.left.map.toAddMonoidHom hl (hk (hu hy))) ?_
  exact ((maps_multiple p (B.op i) (preserves B F hm hs i)).iterate _) (maps_multiple p g.toAddMonoidHom hv hz)

variable [Algebra (FunctionField n) K] (H : Descent.Basis (FunctionField n) K d) (h : Extends D ordinary)

include T H h in
theorem arithmetic (ha : A.Arithmetic E) (hc : C.Arithmetic G) : B.Arithmetic F := by
  obtain ⟨S,hS,hw,hA,hC⟩ := Spread.exists_support H h
    ((T.nilpotent E F G).and ((on_lattice A E ha).and (on_lattice C G hc)))
  apply of_lattice B F hS
  filter_upwards [hA hS,hC hS] with p h₁ h₂ hp i
  exact hw hS p i (h₁ hp i) (h₂ hp i)

end Sequence

end Exact

end
end SharpPeriods.Mixed
