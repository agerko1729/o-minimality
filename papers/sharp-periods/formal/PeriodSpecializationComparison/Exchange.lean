module

public import PeriodFilteredAction.Theorem
public import PeriodSpecializationMonodromy.Theorem

@[expose] public section

/-!
# Strict equality on the monodromy filtrations
-/

namespace SharpPeriods.SpecializationComparison

open Set Function SpecializationRelative SpecializationPiece CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles

set_option autoImplicit false

noncomputable section

/-!
## The comparison on graph sections
-/

section omjet

variable {R M L : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
  (q : M ≃ₗ[R] L)

def jets : Jet M ≃ₗ[R] Jet L where
  toLinearMap := jet q.toLinearMap
  invFun := jet q.symm.toLinearMap
  left_inv _ := Finsupp.ext fun _ => q.symm_apply_apply _
  right_inv _ := Finsupp.ext fun _ => q.apply_symm_apply _

theorem equivalent (U : Submodule R M) (V : Submodule R L) :
    U.map q.toLinearMap = V ↔ ∀ v,v ∈ U ↔ q v ∈ V := by
  constructor
  · rintro rfl v
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  intro h
  ext w
  rw [Submodule.mem_map_equiv,h,q.apply_symm_apply]

theorem flags (U : ℕ → Submodule R M) (V : ℕ → Submodule R L) (e : ∀ i,(U i).map q.toLinearMap = V i) :
    (flag U).map (jets q).toLinearMap = flag V := by
  refine (equivalent _ _ _).mpr (fun v => forall_congr' (fun j => ?_))
  exact (equivalent _ _ _).mp (e j) (v j)

variable [Algebra ℂ R] [Algebra.Smooth ℂ R] [Module.Finite R M] [Module.Finite R L]
  {F : FormalConnection.Flat R M} {G : FormalConnection.Flat R L} {g : R}
  (A : KM F g) (B : KM G g) (a : ℚ)

theorem jumps : (A.V a).map (jets q).toLinearMap = B.V a ∧
    (above A a).map (jets q).toLinearMap = above B a :=
  (SpecializationRelative.verified.natural (SpecializationAffine.functions g) (SpecializationAffine.functions_uniform g)
    A B q.toLinearMap a).2 q.surjective

theorem induced_map {U : Submodule R (Jet M)} {V : Submodule R (Jet L)} (e : U.map (jets q).toLinearMap = V) :
    (induced A a U).map (iso A B a q).toLinearMap = induced B a V :=
  strict _ _ _ _ ((equivalent _ _ _).mp e)

end omjet

/-!
## Strict equality on the monodromy filtrations
-/

section omrel

variable {R M L : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
  (q : M ≃ₗ[R] L)
theorem relative_iso {l : ℕ} {N : Module.End R M} {T : Module.End R L}
    {W : Fin (l+1) → Submodule R M} {Y : Fin (l+1) → Submodule R L}
    (h : T.comp q.toLinearMap = q.toLinearMap.comp N) (hw : ∀ i,(W i).map q.toLinearMap = Y i)
    (c : Fin l → ℤ) (k : ℤ) :
    (RelativeMonodromy.relative N W c k).map q.toLinearMap = RelativeMonodromy.relative T Y c k := by
  have he (v) : T (q v) = q (N v) := LinearMap.congr_fun h v
  have ht (w) : N (q.symm w) = q.symm (T w) := by apply q.injective;rw [← he,q.apply_symm_apply,q.apply_symm_apply]
  have r (i) : MapsTo q (W i) (Y i) := fun v hv => ((equivalent _ _ _).mp (hw i) v).mp hv
  have s (i) : MapsTo q.symm (Y i) (W i) := by
    intro w hw'
    apply ((equivalent _ _ _).mp (hw i) _).mpr
    rwa [q.apply_symm_apply]
  exact le_antisymm
    (Submodule.map_le_iff_le_comap.mpr (RelativeMonodromy.equivariant c q.toLinearMap.toAddMonoidHom he r k))
    (fun w hv => ⟨q.symm w,RelativeMonodromy.equivariant c q.symm.toLinearMap.toAddMonoidHom ht s k hv,
      q.apply_symm_apply w⟩)

end omrel

end
end SharpPeriods.SpecializationComparison
