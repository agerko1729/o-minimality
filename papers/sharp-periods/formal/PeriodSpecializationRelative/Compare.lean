module

public import PeriodSpecializationRelative.Tensor

@[expose] public section

/-!
# The tensor formula and preservation on both sides of a jump
-/

namespace SharpPeriods.SpecializationRelative

open Set Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N] {F : FormalConnection.Flat R M}
  {G : FormalConnection.Flat R N} {g : R} (A : KM F g) (B : KM G g)

omit [Algebra ℂ R] in
theorem map_copy (f : M →ₗ[R] N) (m : M) (v : Jet R) : jet f (copy m v) = copy (f m) v := by
  ext j
  simp only [apply_jet,copied,map_smul]

theorem map_tensor (U : KM (scalar R) g) (f : M →ₗ[R] N) (a : ℚ) :
    (tensor M U a).map (jet f) ≤ tensor N U a := by
  refine Submodule.map_le_iff_le_comap.mpr (iSup_le fun m => ?_)
  rintro _ ⟨v,hv,rfl⟩
  rw [Submodule.mem_comap,map_copy]
  exact into _ _ hv

theorem onto_tensor (U : KM (scalar R) g) (f : M →ₗ[R] N) (hs : Surjective f) (a : ℚ) :
    (tensor M U a).map (jet f) = tensor N U a := by
  apply le_antisymm (map_tensor U f a)
  refine iSup_le fun n => ?_
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨m,rfl⟩ := hs n
  exact ⟨copy m v,into U m hv,map_copy f m v⟩

variable [Algebra.Smooth ℂ R] [Module.Finite R M] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))
theorem formula : A.V = tensor M (structureSheaf D g) := unique A (canonical F D g)

include D in
theorem uniform : Uniform A := by
  unfold Uniform
  rw [unique A (canonical F D g)]
  exact canonical_uniform F D g

variable [Module.Finite R N]
include D
theorem preserves (f : M →ₗ[R] N) (a : ℚ) : (A.V a).map (jet f) ≤ B.V a := by
  rw [formula A D,formula B D]
  exact map_tensor _ _ _

theorem onto (f : M →ₗ[R] N) (hs : Surjective f) (a : ℚ) : (A.V a).map (jet f) = B.V a := by
  rw [formula A D,formula B D]
  exact onto_tensor _ _ hs _

theorem onto_above (f : M →ₗ[R] N) (hs : Surjective f) (a : ℚ) : (above A a).map (jet f) = above B a := by
  simp only [above,Submodule.map_iSup,onto A B D f hs]

end
end SharpPeriods.SpecializationRelative
