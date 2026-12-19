module

public import PeriodNearby.Morphisms

@[expose] public section

/-!
# Combining the rational factors across an exact sequence
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {E : EulerOp R M} {D : EulerOp R N} {f : M →ₗ[R] N} (h : Morphism E D f)

include h in
theorem glue_tame {L : Submodule R M} (hl : E.Stable L) {p q : List ℚ}
    (hp : E.Tame (L ⊓ f.ker) p) (hq : D.Tame (L.map f) q) : E.Tame L (q++p) := by
  refine ⟨hl,fun x hx => ?_⟩
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := hq.factors (show f x ∈ L.map f from ⟨x,hx,rfl⟩)
  change D.t • f v = D.run q (f x) at he
  let y := E.run q x - E.t • v
  have hy : y ∈ L ⊓ f.ker := by
    refine ⟨L.sub_mem (E.run_mem hl q hx) (L.smul_mem _ hv),?_⟩
    change f (E.run q x - E.t • v) = 0
    rw [map_sub,h.run,map_smul,h.t,he,sub_self]
  rw [E.run_append,show E.run q x = y + E.t • v from (sub_add_cancel _ _).symm,map_add]
  exact (lower L E.t).add_mem (lower_mono inf_le_left _ (hp.factors hy))
    (E.run_mem (E.lower_stable hl) p (lower_mem _ _ hv))

include h in
theorem glue_full {L : Submodule R M} (hp : ∀ x ∈ f.ker, ∃ k : ℕ, E.t^k • x ∈ L)
    (hq : Full D.t (L.map f)) : Full E.t L := by
  intro x
  obtain ⟨k,v,hv,he⟩ := hq (f x)
  have ht : E.t^k • x - v ∈ f.ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,he,h.t,sub_self]
  obtain ⟨l,hl⟩ := hp _ ht
  refine ⟨l+k,?_⟩
  rw [pow_add,mul_smul]
  rw [smul_sub] at hl
  simpa only [sub_add_cancel] using L.add_mem hl (L.smul_mem (E.t^l) hv)

theorem full_lower {t : R} {L : Submodule R M} (hl : Full t L) (k : ℕ) : Full t (lower L (t^k)) := by
  intro x
  obtain ⟨l,hh⟩ := hl x
  exact ⟨k+l,by rw [pow_add,mul_smul]; exact lower_mem _ _ hh⟩

end SharpPeriods.Nearby
