module

public import PeriodDiagramKatz.Node
public import PeriodAlgebraicBundleForms

@[expose] public section

/-!
# Finiteness of a quotient represented by relative affine forms
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

open AlgebraicBundleForms

variable {K M E : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup E] [Module K E]

/-- Any vector space represented surjectively by cycles, with
boundaries sent to zero, is finite if the source cohomology is. -/
theorem represented {d : M → M} (A : Representation K M d) (f : M →ₗ[K] E)
    (hz : ∀ w, f (d w) = 0) (hs : ∀ y, ∃ w, d w = 0 ∧ f w = y) : Module.Finite K E := by
  have := A.finite
  let u := f.comp (A.code.symm.toLinearMap.comp A.C.Z.subtype)
  have he : u.range.FG := Triangular.finite_range u A.C.cls ⊥ Submodule.fg_bot (by
    intro x hx
    obtain ⟨v,hv⟩ := (A.C.exact x).mp hx
    have hd : d (A.code.symm v) = A.code.symm x.val := by
      apply A.code.injective
      rw [A.rule,A.code.apply_symm_apply,A.code.apply_symm_apply,hv]
    change f (A.code.symm x.val) = 0
    rw [← hd,hz])
  have e : u.range = ⊤ := by
    refine top_unique fun y _ => ?_
    obtain ⟨w,hw,ew⟩ := hs y
    have hh : A.C.d (A.code w) = 0 := by rw [← A.rule,hw,map_zero]
    exact ⟨⟨_,hh⟩,(congrArg f (A.code.symm_apply_apply w)).trans ew⟩
  exact ⟨e ▸ he⟩

attribute [local instance] seriesModule

variable {I R : Type} [CommRing R] [Algebra K R] [Fintype I] [CharZero K] [Algebra.FiniteType K R]

theorem finite_projection (P : Coframe.Coordinates K R I) (f : Alt.Space I R →ₗ[K] E)
    (hz : ∀ w, f (Alt.delta P.frame w) = 0)
    (hs : ∀ y, ∃ w, Alt.delta P.frame w = 0 ∧ f w = y) : Module.Finite K E := by
  let e := P.mixed.restrictScalars K
  have hh (w) : e (Coframe.differential w) = Alt.delta P.frame (e w) := Subtype.ext (P.bundle_d w)
  apply represented (affine P).some (f.comp e.toLinearMap)
  · intro w
    change f (e (Coframe.differential w)) = 0
    rw [hh,hz]
  · intro y
    obtain ⟨w,hw,ew⟩ := hs y
    refine ⟨e.symm w,e.injective ?_,(congrArg f (e.apply_symm_apply w)).trans ew⟩
    rw [hh,e.apply_symm_apply,hw,map_zero]

end SharpPeriods.DiagramKatz
