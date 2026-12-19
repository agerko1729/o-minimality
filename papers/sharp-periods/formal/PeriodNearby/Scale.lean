module

public import PeriodNearby.FiniteLift
public import PeriodNearby.Gluing

@[expose] public section

/-!
# Scaling lifts to construct a logarithmic lattice on an extension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {E : EulerOp R M} {D : EulerOp R N} {f : M →ₗ[R] N} (h : Morphism E D f)

theorem shift_op (n : ℕ) (x : M) :
    E.op (E.t^n • x) = E.t^n • E.op x + E.constants (n:ℚ) • (E.t^n • x) := by
  have he := E.step_pow n 0 x
  simp only [EulerOp.apply_step,map_zero,zero_smul,sub_zero,zero_add] at he
  exact sub_eq_iff_eq_add.mp he

variable {P L U : Submodule R M} (k : ℕ)

theorem scaled_stable (hp : E.Stable P) (hu : Set.MapsTo E.op L (↑(L ⊔ U) : Set M))
    (hs : lower U (E.t^k) ≤ P) : E.Stable (P ⊔ lower L (E.t^k)) := by
  let Z := P ⊔ lower L (E.t^k)
  have hl : P ≤ Z := le_sup_left
  have hr : lower L (E.t^k) ≤ Z := le_sup_right
  intro x hx
  obtain ⟨a,ha,b,⟨y,hy,rfl⟩,rfl⟩ := mem_sup.mp hx
  change E.op (a + E.t^k • y) ∈ Z
  rw [map_add,shift_op]
  refine Z.add_mem (hl (hp ha)) (Z.add_mem ?_ (Z.smul_mem _ (hr (lower_mem _ _ hy))))
  obtain ⟨z,hz,u,hu',he⟩ := mem_sup.mp (hu hy)
  rw [← he,smul_add]
  exact Z.add_mem (hr (lower_mem _ _ hz)) (hl (hs (lower_mem _ _ hu')))

theorem scaled_image (hp : P ≤ f.ker) (r : R) :
    (P ⊔ lower L r).map f = lower (L.map f) r := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨a,ha,b,⟨y,hy,rfl⟩,rfl⟩ := mem_sup.mp hv
    change f (a + r • y) ∈ _
    rw [map_add,show f a = 0 from hp ha,zero_add,map_smul]
    exact lower_mem _ _ ⟨y,hy,rfl⟩
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨r • y,(show lower L r ≤ _ from le_sup_right) (lower_mem _ _ hy),map_smul _ _ _⟩

theorem scaled_ker (hp : P ≤ f.ker) (r : R) (hn : Function.Injective (fun x : N => r • x))
    (hk : lower (L ⊓ f.ker) r ≤ P) : (P ⊔ lower L r) ⊓ f.ker = P := by
  refine le_antisymm ?_ (le_inf le_sup_left hp)
  rintro z ⟨hz,hz'⟩
  obtain ⟨a,ha,b,⟨y,hy,rfl⟩,rfl⟩ := mem_sup.mp hz
  change f (a + r • y) = 0 at hz'
  rw [map_add,show f a = 0 from hp ha,zero_add,map_smul] at hz'
  have ht : f y = 0 := hn (hz'.trans (smul_zero _).symm)
  exact P.add_mem ha (hk (lower_mem _ _ ⟨hy,ht⟩))

end SharpPeriods.Nearby
