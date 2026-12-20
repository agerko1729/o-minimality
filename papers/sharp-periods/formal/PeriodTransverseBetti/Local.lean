module

public import PeriodTransverseBetti.Coefficients

@[expose] public section

/-!
# Detecting a quasi-isomorphism after inverse image by cofinal neighborhoods
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Left exactness computes cohomology in degree zero
-/

section n0zero

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open HomologicalComplex
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
  (K : CochainComplex A ℕ)

abbrev run := F.mapHomologicalComplex (.up ℕ)
def first : F.obj (K.cycles 0) ≅ ((run F).obj K).cycles 0 :=
  (KernelFork.mapIsLimit _ (K.cyclesIsKernel 0 1 (ComplexShape.next_eq' _ rfl)) F).conePointUniqueUpToIso
    (((run F).obj K).cyclesIsKernel 0 1 (ComplexShape.next_eq' _ rfl))

theorem first_eq : (first F K).hom ≫ ((run F).obj K).iCycles 0 = F.map (K.iCycles 0) :=
  (KernelFork.mapIsLimit _ (K.cyclesIsKernel 0 1 (ComplexShape.next_eq' _ rfl)) F).conePointUniqueUpToIso_hom_comp
    (((run F).obj K).cyclesIsKernel 0 1 (ComplexShape.next_eq' _ rfl)) WalkingParallelPair.zero

variable {K} {L : CochainComplex A ℕ} (u : K ⟶ L)
theorem zero_iff : QuasiIsoAt u 0 ↔ IsIso (cyclesMap u 0) := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have e := homologyπ_naturality u 0
  change K.isoHomologyπ₀.hom ≫ _ = _ ≫ L.isoHomologyπ₀.hom at e
  constructor
  · intro h;let _ := h;exact IsIso.of_isIso_fac_right e.symm
  intro h;let _ := h;exact IsIso.of_isIso_fac_left e

theorem left_zero (h : QuasiIsoAt u 0) : QuasiIsoAt ((run F).map u) 0 := by
  let _ := (zero_iff u).mp h
  have he : (first F K).hom ≫ cyclesMap ((run F).map u) 0 = F.map (cyclesMap u 0) ≫ (first F L).hom := by
    apply (cancel_mono (((run F).obj L).iCycles 0)).mp
    rw [Category.assoc,Category.assoc,cyclesMap_i,←Category.assoc,first_eq,first_eq,←F.map_comp,cyclesMap_i,F.map_comp]
    rfl
  exact (zero_iff _).mpr (IsIso.of_isIso_fac_left he)

end n0zero

/-!
## Detecting a quasi-isomorphism after inverse image by cofinal neighborhoods
-/

section n0along

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open RelativeBetti
variable (i : X ⟶ Y)

instance (x : X) : PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor Mod x) := by
  let f := TopCat.Presheaf.stalkFunctor Mod x
  have _ : f.PreservesHomology := by
    apply (f.exact_tfae.out 3 1).mpr
    intro S h
    have t := (f.preservesFiniteColimits_tfae.out 4 1).mp (inferInstance : PreservesFiniteColimits f)
    have hf : Mono (f.map S.f) := (ModuleCat.mono_iff_injective _).mpr
      (TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective (fun U =>
        (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app S.f).mp h.mono_f (op U))) x)
    exact ShortComplex.ShortExact.mk' (t S h).left hf (t S h).right
  exact f.preservesFiniteLimits_of_preservesHomology

theorem along {K L : CochainComplex (Sh Y) ℕ} (a : K ⟶ L)
    (h : ∀ (x : X) (U : Opens Y),i x∈U → ∃V : Opens Y,i x∈V ∧ V≤U ∧ QuasiIso ((evaluated V).map a)) :
    QuasiIso ((run (back i)).map a) := by
  let g := (Image.incN Y).map a
  refine ⟨fun n => (Image.exact_at (back i) a n).mpr (back_iso i _ fun x => ?_)⟩
  apply (Image.exact_at (stalk (i x)) a n).mp
  refine (Image.exact_at (TopCat.Presheaf.stalkFunctor Mod (i x)) g n).mpr (Image.local_stalk _ _ fun U hx => ?_)
  obtain ⟨V,hv,hi,he⟩ := h x U hx
  exact ⟨V,hv,hi,(Image.exact_at (Image.sections V) g n).mp ((quasiIso_iff _).mp he n)⟩

instance (U : Opens X) : PreservesFiniteLimits (global U) :=
  comp_preservesFiniteLimits (Image.inc X) (Image.sections U)

end n0along

end
end SharpPeriods.TransverseBetti
