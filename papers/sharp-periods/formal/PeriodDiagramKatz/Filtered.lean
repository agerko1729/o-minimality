module

public import PeriodDiagramKatz.Hom

@[expose] public section

/-!
# Induction on a filtration by leading cohomology classes
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

variable {K : Type} [Field K] {n d : ℕ} {D : Calculus K (Fin n)}
  [Algebra (FunctionField n) K] (F : Descent.Basis (FunctionField n) K d) (hD : Extends D ordinary)
variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {A : Connection D M} {B : Connection D N}

variable {U : Type} [AddCommGroup U] [Module K U] (f : U →ₗ[K] M) (g : U →ₗ[K] N)
  {W : Submodule K M} (hs : Stable A W) (ht : Stable A f.range)

include F hD in
/-- Simultaneous lifts need only exist on representatives. In particular
no splitting of the filtration by flat maps is required. -/
theorem step
    (hl : ∀ i x, ∃ y, f y = A.op i (f x) ∧ g y = B.op i (g x))
    (hv : ∀ x, g x = 0 → f x ∈ W)
    (ha : Global hs.connection) (hb : Global B) : Global ht.connection := by
  let R := (f.prod g).range
  have hr : Stable (sum A B) R := by
    rintro i _ ⟨x,rfl⟩
    obtain ⟨y,hy,ey⟩ := hl i x
    exact ⟨y,Prod.ext hy ey⟩
  let π : Hom hr.connection B := ⟨(LinearMap.snd K M N).comp R.subtype,fun _ _ => rfl⟩
  let p := (LinearMap.fst K M N).comp R.subtype
  have h (z : π.map.ker) : p z.val ∈ W := by
    obtain ⟨x,hx⟩ := z.val.property
    have hx₁ : f x = p z.val := congrArg Prod.fst hx
    rw [← hx₁]
    exact hv x ((congrArg Prod.snd hx).trans z.property)
  let ι : Hom (stable_ker π).connection hs.connection :=
    ⟨(p.comp π.map.ker.subtype).codRestrict W h,fun _ _ => Subtype.ext rfl⟩
  have hi : Injective ι.map := by
    intro x y he
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val he)
      ((show x.val.val.2 = 0 from x.property).trans (show y.val.val.2 = 0 from y.property).symm)))
  have hy := Global.sequence F hD (seq π) (subspace F hD ι hi ha) hb
  have hg (z : R) : p z ∈ f.range := by
    obtain ⟨x,hx⟩ := z.property
    exact ⟨x,congrArg Prod.fst hx⟩
  let q : Hom hr.connection ht.connection := ⟨p.codRestrict _ hg,fun _ _ => Subtype.ext rfl⟩
  refine image F hD q ?_ hy
  rintro ⟨_,x,rfl⟩
  exact ⟨⟨(f x,g x),x,rfl⟩,Subtype.ext rfl⟩

end SharpPeriods.DiagramKatz
