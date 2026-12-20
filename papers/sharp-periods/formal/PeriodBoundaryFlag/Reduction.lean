module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import PeriodBoundaryFlag.Grades

@[expose] public section

/-!
# Testing the two filtrations by dimensions on the closed fiber
-/

namespace SharpPeriods.BoundaryFlag

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Arbitrary lattice bases evaluate to bases in the special fiber
-/

section d1basis

open scoped Classical
variable {R M k N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Field k] [AddCommGroup N] [Module k N] {φ : R →+* k} (s : M →ₛₗ[φ] N)
  {P : Submodule R M} {ι : Type} [Fintype ι] (b : Module.Basis ι R P)
def span (P : Submodule R M) := Submodule.span k (s '' (P : Set M))
def vectors := fun i => s (b i).val

theorem combination (c : ι → R) :
    s (b.equivFun.symm c).val = ∑i,φ (c i) • vectors s b i := by
  change (s.comp P.subtype) (b.equivFun.symm c)=_
  rw [Module.Basis.equivFun_symm_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => (s.comp P.subtype).map_smulₛₗ _ _

theorem span_vectors : span s P = Submodule.span k (range (vectors s b)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    let x : P := ⟨v,hv⟩
    have h := combination s b (b.equivFun x)
    rw [LinearEquiv.symm_apply_apply] at h
    rw [show s v = _ from h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨_,(b i).prop,rfl⟩)

variable [RingHomSurjective φ]
theorem span_eq (P : Submodule R M) : span s P = P.map s :=
  le_antisymm (Submodule.span_le.mpr fun _ h => h) (fun _ h => Submodule.subset_span h)

variable {s} {t : R}
theorem independent (h : Reduction s t) (p : Saturated P) : LinearIndependent k (vectors s b) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
  choose a ha using fun i => RingHomSurjective.is_surjective (σ:=φ) (c i)
  have hv : s (b.equivFun.symm a).val = 0 := by rw [combination];simpa only [ha] using hc
  obtain ⟨u,hu⟩ := h.kernel _ hv
  have hp : u∈P := p _ h.prime.ne_zero u (hu.symm ▸ (b.equivFun.symm a).prop)
  have he : t • (⟨u,hp⟩:P)=b.equivFun.symm a := Subtype.ext hu
  have hz := congrArg b.equivFun he
  rw [map_smul,LinearEquiv.apply_symm_apply] at hz
  rw [←ha,←hz,Pi.smul_apply,smul_eq_mul,map_mul,h.zero,zero_mul]

end d1basis

/-!
## Testing the two filtrations by dimensions on the closed fiber
-/

section d1dim

variable {R M k N : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [Field k] [AddCommGroup N] [Module k N]
  {φ : R →+* k} [RingHomSurjective φ] (s : M →ₛₗ[φ] N) {t : R}
variable [Module.Finite R M] [Module.IsTorsionFree R M]
variable {s} (h : Reduction s t) {P Q : Submodule R M}
include h
theorem dimension (p : Saturated P) : Module.finrank k (P.map s) = Module.finrank R P := by
  let b := Module.finBasis R P
  rw [←span_eq,span_vectors s b,finrank_span_eq_card (independent b h p),Fintype.card_fin]

variable [Module.Finite k N]
theorem criterion_dimension (p : Saturated P) (q : Saturated Q) :
    Saturated (P⊔Q) ↔ Module.finrank k ↥(P.map s ⊓ Q.map s) = Module.finrank R ↥(P⊓Q) := by
  rw [←dimension h (p.inf q)]
  refine ⟨fun e => by rw [intersections h e],fun e => reflects h p q ?_⟩
  exact Submodule.eq_of_le_of_finrank_eq (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)) e.symm

variable {l : ℕ} (F : ℤ → Submodule R M) (W : Fin (l+1) → Submodule R M)
  (d : Antitone F) (a : Monotone W) (f : ∃p,F p = ⊤) (w : W (Fin.last l)=⊤)
  (hf : ∀p,Saturated (F p)) (hw : ∀i,Saturated (W i))

include d a f w hf hw in
theorem dimensions : FreeGrades F W ↔ ∀i p,
    Module.finrank k ↥((F p).map s ⊓ (W i).map s) = Module.finrank R ↥(F p ⊓ W i) := by
  rw [criterion F W a d f w]
  exact forall_congr' fun i => forall_congr' fun p => criterion_dimension h (hf p) (hw i)

end d1dim

end
end SharpPeriods.BoundaryFlag
