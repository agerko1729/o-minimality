module

public import PeriodKashiwaraLimit

@[expose] public section

/-!
# Dimension of the induced filtration on a quotient
-/

noncomputable section

namespace SharpPeriods.KashiwaraNumbers

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]
open KashiwaraLimit (Shift Horizontal grade restrict flags)
open Module (finrank)
variable [FiniteDimensional ℂ V]


abbrev dim (A : Submodule ℂ V) : ℤ := finrank ℂ A
def jump (L U A : Submodule ℂ V) : ℤ := dim (A⊓U)-dim (A⊓L)

theorem dimension (A B : Submodule ℂ V) : dim (A⊔B)+dim (A⊓B)=dim A+dim B := by
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

theorem nullity {E : Type} [AddCommGroup E] [Module ℂ E] (f : V →ₗ[ℂ] E) (A : Submodule ℂ V) :
    dim (A.map f)=dim A-dim (A ⊓ f.ker) := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq A,Submodule.map_comap_subtype] at h
  unfold dim
  omega

theorem image_dim (L U A : Submodule ℂ V) (t : L≤U) :
    dim ((A ⊓ U).map L.mkQ)=jump L U A := by
  rw [nullity,Submodule.ker_mkQ,inf_assoc,inf_eq_right.mpr t]
  rfl

theorem grade_dim (L U A : Submodule ℂ V) (t : L≤U) :
    dim (L ⊔ (U ⊓ A))=dim L+jump L U A := by
  have h := dimension L (U ⊓ A)
  rw [← inf_assoc,inf_eq_left.mpr t,inf_comm L A,inf_comm U A] at h
  rw [inf_comm U A,jump]
  omega


end SharpPeriods.KashiwaraNumbers
