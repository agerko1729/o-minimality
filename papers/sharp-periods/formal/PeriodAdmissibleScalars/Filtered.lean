module

public import PeriodAdmissibleScalars.Contraction

@[expose] public section

/-!
# Coefficient extraction preserves rational data
-/

noncomputable section

namespace SharpPeriods.AdmissibleScalars

open Set Function AdmissibleWeights
open RelativeMonodromy (Relative)

variable {K V L Z : Type} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module L Z]
  {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
  {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}

open Module
open scoped BigOperators

variable [Algebra K L] [Module K Z] [IsScalarTower K L Z] {I : Type} [Fintype I]
  (b : Basis I K V) (d : Basis I L Z) (f : V →ₗ[K] Z)
  (same : ∀ i,f (b i)=d i)
variable (u : L →ₗ[K] K)
include same

theorem extract (X : Submodule K V) : MapsTo (contract b d u) (extend (L:=L) f.toAddMonoidHom X) X := by
  let Y : Submodule L Z :=
    { carrier := {z | ∀ a : L,contract b d u (a • z) ∈ X}
      zero_mem' := by simp
      add_mem' := fun hx hy a => by rw [smul_add,map_add];exact X.add_mem (hx a) (hy a)
      smul_mem' := fun c _ hx a => by rw [smul_smul];exact hx _ }
  have h : extend f.toAddMonoidHom X ≤ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩ a
    change contract b d u (a • f x) ∈ X
    rw [elementary b d f same]
    exact X.smul_mem _ hx
  exact fun z hz => by
    change contract b d u z ∈ X
    simpa only [one_smul] using h hz 1

theorem exchange (t : ∀ x,A (f x)=f (N x)) (z : Z) :
    N (contract b d u z)=contract b d u (A z) := by
  rw [← d.sum_repr z]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← same,map_smul A,t,elementary b d f same,elementary b d f same,map_smul]

theorem backward (t : ∀ x,A (f x)=f (N x))
    (w : ∀ i,U i=extend f.toAddMonoidHom (W i)) : Respects A N U W (contract b d u) :=
  ⟨exchange b d f same u t,fun i => (w i).symm ▸ extract b d f same u (W i)⟩


end SharpPeriods.AdmissibleScalars
