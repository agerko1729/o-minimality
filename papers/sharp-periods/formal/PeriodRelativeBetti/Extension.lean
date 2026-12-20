module

public import PeriodRelativeBetti.Principal

@[expose] public section

/-!
# Finite generation across an exact segment and a surjective relation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Module LinearMap

namespace Extension

variable {R A B C M : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
  [Module.Finite R A] [Module.Finite R C]

/-- In a Noetherian setting, inclusions of the kernel in the
preceding image suffice for finite generation of the middle. -/
theorem finite (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.ker ≤ f.range) : Module.Finite R B := by
  let _ : Module.Finite R f.range := Module.Finite.of_surjective _ f.surjective_rangeRestrict
  let _ : Module.Finite R g.ker := Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  let _ : Module.Finite R (B ⧸ g.ker) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient g.ker

/-- A common source can replace an actual connecting morphism.
Apply this to cycles that split on a cover by two opens. -/
theorem joint (a : A →ₗ[R] B) (b : M →ₗ[R] B) (c : M →ₗ[R] C)
    (hb : Function.Surjective b) (h : ∀ x, c x = 0 → b x ∈ a.range) : Module.Finite R B := by
  let e := b.prod c
  let L := e.range
  let p := (fst R B C).domRestrict L
  let q := (snd R B C).domRestrict L
  let _ : Module.Finite R a.range := Module.Finite.of_surjective _ a.surjective_rangeRestrict
  have hl (x : q.ker) : p x.val ∈ a.range := by
    obtain ⟨z,hz⟩ := x.val.property
    have hy : c z = 0 := (congrArg Prod.snd hz).trans x.property
    have hx : b z = p x.val := congrArg Prod.fst hz
    rw [← hx]
    exact h z hy
  let v := (p.domRestrict q.ker).codRestrict a.range hl
  have hv : Function.Injective v := by
    intro x y he
    refine Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val he) ?_))
    exact (show q x.val = 0 from x.2).trans y.2.symm
  let _ : Module.Finite R q.ker := Module.Finite.of_injective v hv
  let _ : Module.Finite R (L ⧸ q.ker) := Module.Finite.equiv q.quotKerEquivRange.symm
  let _ : Module.Finite R L := Module.Finite.of_submodule_quotient q.ker
  exact Module.Finite.of_surjective p fun x => by
    obtain ⟨y,rfl⟩ := hb x
    exact ⟨e.rangeRestrict y,rfl⟩

end Extension

end SharpPeriods.RelativeBetti
