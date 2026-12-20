module

public import PeriodRelativeBetti.Principal
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic

@[expose] public section

/-!
# Extending linear functionals from boundaries and cycles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set Module LinearMap
open scoped Classical

namespace Principal

variable {R M P N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]

/-- Projection onto a kernel when the image is projective. -/
theorem retract (f : M →ₗ[R] P) [Projective R f.range] :
    ∃ p : M →ₗ[R] f.ker, ∀ x : f.ker, p x.val = x := by
  let a := f.rangeRestrict
  obtain ⟨g,hg⟩ := a.exists_rightInverse_of_surjective f.range_rangeRestrict
  let b := LinearMap.id - g.comp a
  have hb (x : M) : b x ∈ f.ker := by
    have he := congrArg Subtype.val (LinearMap.congr_fun hg (a x))
    change f (g (a x)) = f x at he
    change f (x - g (a x)) = 0
    rw [map_sub,he,sub_self]
  refine ⟨b.codRestrict _ hb,fun x => Subtype.ext ?_⟩
  have hx : a x.val = 0 := Subtype.ext x.2
  change x.val - g (a x.val) = x.val
  rw [hx,map_zero,sub_zero]

/-- Factor a map through the image of another map. -/
theorem through (f : M →ₗ[R] P) (v : M →ₗ[R] N) (h : f.ker ≤ v.ker) :
    ∃ b : f.range →ₗ[R] N, b.comp f.rangeRestrict = v := by
  let e := f.quotKerEquivRange
  refine ⟨(f.ker.liftQ v h).comp e.symm.toLinearMap,LinearMap.ext fun x => ?_⟩
  have he : e (f.ker.mkQ x) = f.rangeRestrict x := rfl
  change f.ker.liftQ v h (e.symm (f.rangeRestrict x)) = v x
  rw [← he,e.symm_apply_apply]
  rfl

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem extends_kernel [Free R P] (f : M →ₗ[R] P) (v : f.ker →ₗ[R] N) :
    ∃ b : M →ₗ[R] N, ∀ x : f.ker, b x.val = v x := by
  let _ := submodule_free f.range
  obtain ⟨p,hp⟩ := retract f
  exact ⟨v.comp p,fun x => congrArg v (hp x)⟩

/-- When the quotient is finitely generated, a nonzero multiple
of the identity on the submodule extends to the ambient module.
The same multiplier works for all classes. -/
theorem multiple (T : Submodule R M) [Module.Finite R (M ⧸ T)] :
    ∃ c : R, c ≠ 0 ∧ ∃ p : M →ₗ[R] T, ∀ x : T, p x.val = c • x := by
  let D := Submodule.torsion R (M ⧸ T)
  obtain ⟨c,hc,hn⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (show Module.IsTorsion R D from Submodule.torsion_isTorsion)
  have kills (y : M ⧸ T) (hy : y ∈ D) : c • y = 0 := congrArg Subtype.val
    (Submodule.mem_annihilator.mp hc (⟨y,hy⟩ : D) Submodule.mem_top)
  let a := D.mkQ.comp T.mkQ
  obtain ⟨g,hg⟩ := a.exists_rightInverse_of_surjective (range_eq_top.mpr
    (D.mkQ_surjective.comp T.mkQ_surjective))
  let b := c • (LinearMap.id - g.comp a)
  have hb (x : M) : b x ∈ T := by
    have h : a (x - g (a x)) = 0 := by
      rw [map_sub,show a (g (a x)) = a x from LinearMap.congr_fun hg _,sub_self]
    apply (Submodule.Quotient.mk_eq_zero T).mp
    change T.mkQ (c • (x - g (a x))) = 0
    rw [map_smul]
    exact kills _ ((Submodule.Quotient.mk_eq_zero D).mp h)
  refine ⟨c,mem_nonZeroDivisors_iff_ne_zero.mp hn,b.codRestrict _ hb,fun x => Subtype.ext ?_⟩
  have hx : a x.val = 0 := by
    change D.mkQ (T.mkQ x.val) = 0
    rw [show T.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero T).mpr x.2,map_zero]
  change c • (x.val - g (a x.val)) = c • x.val
  rw [hx,map_zero,sub_zero]

end Principal

end SharpPeriods.RelativeBetti
