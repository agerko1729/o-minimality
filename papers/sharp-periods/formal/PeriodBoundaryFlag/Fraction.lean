module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import PeriodBoundaryFlag.Reduction

@[expose] public section

/-!
# Canonical extensions and an exact rank criterion
-/

namespace SharpPeriods.BoundaryFlag

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Saturated extension of a meromorphic subspace
-/

section d1frac

open scoped Classical
variable {R M K V : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V]
  (g : M →ₛₗ[algebraMap R K] V)
def Full := ∀v : V, ∃(a:R)(x:M),a ≠ 0 ∧ (algebraMap R K a) • v = g x
abbrev closure (L : Submodule K V) := L.comap g

omit [IsDomain R] in
theorem stable (L : Submodule K V) : Saturated (closure g L) := by
  intro a ha x hx
  change g (a • x)∈L at hx
  rw [g.map_smulₛₗ] at hx
  exact (L.smul_mem_iff (IsFractionRing.to_map_eq_zero_iff.not.mpr ha)).mp hx

variable {g} (h : Full g) {L : Submodule K V}
include h in
omit [IsDomain R] in
theorem recovers : span g (closure g L) = L := by
  apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨v,hv,rfl⟩;exact hv))
  intro v hv
  obtain ⟨a,x,ha,hx⟩ := h v
  have hz : algebraMap R K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha
  apply ((span g (closure g L)).smul_mem_iff hz).mp
  rw [hx]
  exact Submodule.subset_span ⟨x,show g x∈L from hx ▸ L.smul_mem _ hv,rfl⟩

theorem denominator {ι : Type} [Finite ι] (f : ι → K) :
    ∃ (d : R) (u : ι → R),d ≠ 0 ∧ ∀ i,algebraMap R K (u i) = algebraMap R K d * f i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) f
  choose u hu using hd
  exact ⟨d,u,nonZeroDivisors.ne_zero d.2,by simpa only [Algebra.smul_def] using hu⟩

theorem clears (P : Submodule R M) {x : V} (hx : x ∈ span g P) :
    ∃ (a : R) (y : M),a ≠ 0 ∧ y∈P ∧ algebraMap R K a • x=g y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨1,y,one_ne_zero,hy,by rw [map_one,one_smul]⟩
  | zero => exact ⟨1,0,one_ne_zero,P.zero_mem,by rw [smul_zero,map_zero]⟩
  | add x y _ _ a b =>
    obtain ⟨a,v,ha,hv,he⟩ := a
    obtain ⟨b,w,hb,hw,h'e⟩ := b
    refine ⟨a*b,b•v+a•w,mul_ne_zero ha hb,P.add_mem (P.smul_mem _ hv) (P.smul_mem _ hw),?_⟩
    rw [map_add,g.map_smulₛₗ,g.map_smulₛₗ,←he,←h'e,map_mul,smul_add,smul_smul,smul_smul,mul_comm]
  | smul a x _ b =>
    obtain ⟨u,v,hu,hv,he⟩ := b
    obtain ⟨d,w,hd,hw⟩ := denominator (R:=R) (fun _ : Unit => a)
    refine ⟨d*u,w () • v,mul_ne_zero hd hu,P.smul_mem _ hv,?_⟩
    rw [g.map_smulₛₗ,hw,←he,map_mul,smul_smul,smul_smul,mul_right_comm]

theorem restricts {P : Submodule R M} (hg : Injective g) (hP : Saturated P) :
    closure g (span g P) = P := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩)
  obtain ⟨d,v,hd,hv,he⟩ := clears P hx
  apply hP d hd
  rw [show d • x = v from hg ((g.map_smulₛₗ _ _).trans he)]
  exact hv

end d1frac

/-!
## The generic and closed fibers of a saturated extension
-/

section d1generic

open scoped Classical
variable {R M K V : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V]
  (g : M →ₛₗ[algebraMap R K] V)
variable {g} {P : Submodule R M} {ι : Type} [Fintype ι] (b : Module.Basis ι R P)
theorem generic_independent (h : Injective g) : LinearIndependent K (vectors g b) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
  obtain ⟨d,u,hd,hu⟩ := denominator (R:=R) c
  have hz : g (b.equivFun.symm u).val = 0 := by
    rw [combination]
    simp only [hu,mul_smul,←Finset.smul_sum,hc,smul_zero]
  have he : b.equivFun.symm u = 0 := Subtype.ext (h (hz.trans (map_zero g).symm))
  have hj : u = 0 := b.equivFun.symm.injective (he.trans (map_zero _).symm)
  exact (mul_eq_zero.mp ((hu j).symm.trans (by rw [hj,Pi.zero_apply,map_zero]))).resolve_left
    (IsFractionRing.to_map_eq_zero_iff.not.mpr hd)

variable [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R M]
theorem rank (h : Injective g) : Module.finrank K (span g P) = Module.finrank R P := by
  let b := Module.finBasis R P
  rw [span_vectors g b,finrank_span_eq_card (generic_independent b h),Fintype.card_fin]

theorem rank_closure (h : Injective g) (hg : Full g) (L : Submodule K V) :
    Module.finrank R (closure g L) = Module.finrank K L := by rw [←rank h,recovers hg]

omit [Module.IsTorsionFree R M] in
theorem canonical (h : Injective g) (hg : Full g) (L : Submodule K V) :
    ∃!P : Submodule R M, span g P = L ∧ Module.Free R (M ⧸ P) := by
  refine ⟨closure g L,⟨recovers hg,(free _).mpr (stable _ _)⟩,fun Q hQ => ?_⟩
  rw [←hQ.1,restricts h ((free Q).mp hQ.2)]

end d1generic

/-!
## Canonical extensions and an exact rank criterion
-/

section d1rank

open scoped Classical
variable {R M K V : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V]
  (g : M →ₛₗ[algebraMap R K] V)
variable [IsDiscreteValuationRing R] [Module.Finite R M] [Module.IsTorsionFree R M]
  {k N : Type} [Field k] [AddCommGroup N] [Module k N] [Module.Finite k N]
  {φ : R →+* k} [RingHomSurjective φ] (s : M →ₛₗ[φ] N)
  {l : ℕ} (F : ℤ → Submodule K V) (W : Fin (l+1) → Submodule K V)
abbrev center (L : Submodule K V) := (closure g L).map s
def ConstantRanks := ∀i p, Module.finrank k ↥(center g s (F p) ⊓ center g s (W i)) =
  Module.finrank K ↥(F p ⊓ W i)

variable {g s} (hg : Injective g) (h' : Full g) {t : R} (hs : Reduction s t)
include hg h' hs
omit [Module.Finite k N] in
theorem center_dim (L : Submodule K V) : Module.finrank k (center g s L) = Module.finrank K L :=
  (dimension hs (stable _ _)).trans (rank_closure hg h' L)

theorem jumps (P Q : Submodule K V) :
    Module.finrank K ↥(P⊓Q) ≤ Module.finrank k ↥(center g s P ⊓ center g s Q) := by
  rw [←center_dim hg h' hs (P⊓Q)]
  exact Submodule.finrank_mono (le_inf (Submodule.map_mono (Submodule.comap_mono inf_le_left))
    (Submodule.map_mono (Submodule.comap_mono inf_le_right)))

theorem ranks (hf : Antitone F) (hw : Monotone W) (f : ∃p,F p = ⊤) (w : W (Fin.last l) = ⊤) :
    FreeGrades (closure g ∘ F) (closure g ∘ W) ↔ ConstantRanks g s F W := by
  obtain ⟨p,hp⟩ := f
  refine (dimensions hs _ _ (fun _ _ h => Submodule.comap_mono (hf h))
    (fun _ _ h => Submodule.comap_mono (hw h)) ⟨p,by simp [hp]⟩ (by simp [w])
    (fun _ => stable _ _) (fun _ => stable _ _)).trans ?_
  refine forall_congr' fun i => forall_congr' fun q => ?_
  change _ = Module.finrank R (closure g (F q ⊓ W i)) ↔ _
  rw [rank_closure hg h']

end d1rank

end
end SharpPeriods.BoundaryFlag
