module

public import PeriodAdmissibleScalars.Comparison

@[expose] public section

/-!
# Transport along a filtered equivalence
-/

noncomputable section

namespace SharpPeriods.AdmissibleScalars

open Set Function AdmissibleWeights
open RelativeMonodromy (Relative)

variable {K V L Z : Type} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module L Z]
  {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
  {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}


variable {Z' : Type} [AddCommGroup Z'] [Module K Z'] {B : Module.End K Z'}
  {Y : Fin (l+1) → Submodule K Z'} (e : V ≃ₗ[K] Z')
  (t : ∀ v,B (e v)=e (N v)) (w : ∀ i v,e v ∈ Y i ↔ v ∈ W i)

include t w

theorem iso : Expansion N B W Y e.toLinearMap.toAddMonoidHom := by
  have h : Respects B N Y W e.symm.toLinearMap.toAddMonoidHom := by
    constructor
    · intro v
      apply e.injective
      change e (N (e.symm v)) = e (e.symm (B v))
      rw [← t,e.apply_symm_apply,e.apply_symm_apply]
    intro i v hv
    exact (w i _).mp ((e.apply_symm_apply v).symm ▸ hv)
  refine ⟨⟨t,fun i v hv => (w i v).mpr hv⟩,⟨_,h,e.symm_apply_apply⟩,?_⟩
  intro z X m
  rw [← e.apply_symm_apply z]
  exact m _ h

theorem equivariant (c : Fin l → ℤ) (j : Fin (l+1)) (k : ℤ) :
    (tower N W c j k).map e.toLinearMap = tower B Y c j k := by
  have h := ((iso e t w).stage c j k).2
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (h u).mpr hu
  intro hx
  exact ⟨e.symm x,(h _).mp ((e.apply_symm_apply x).symm ▸ hx),e.apply_symm_apply x⟩


end SharpPeriods.AdmissibleScalars
