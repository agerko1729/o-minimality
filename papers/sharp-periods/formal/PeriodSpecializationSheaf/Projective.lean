module

public import PeriodSpecializationSheaf.Finite

@[expose] public section

/-!
# Retractions on a principal cover
-/

namespace SharpPeriods.SpecializationSheaf

open Set Function CategoryTheory AlgebraicGeometry AlgebraicBundle AlgebraicBundleFree.Presented

set_option autoImplicit false

noncomputable section

/-!
## Finite projectivity on the affine site
-/

section f3loc

open scoped AlgebraicGeometry
variable {X : Schemes.Space} (M : X.left.Modules) (U : Op X) (f : Op.ring U)

abbrev mod := Module.compHom (Op.sections (Op.basic U f) M) (loc U f).toRingHom

def link : letI := mod M U f
    Op.sections U M →ₗ[Op.ring U] Op.sections (Op.basic U f) M :=
  letI := mod M U f
  { (take M U f).toAddMonoidHom with map_smul' := scalar M U f }

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem localized : letI := mod M U f
    IsLocalizedModule.Away f (link M U f) := by
  let _ := mod M U f
  refine IsLocalizedModule.Away.mk ?_ (fun x => ?_) (fun _ _ h => ⟨1,by rw [pow_one];exact times f h⟩)
  · apply (Module.End.isUnit_iff _).mpr
    change Bijective (fun v : Op.sections (Op.basic U f) M => loc U f f • v)
    obtain ⟨u,hu⟩ := unit U f
    rw [← hu]
    exact MulAction.bijective u
  obtain ⟨k,w,_,he⟩ := lifts U f x
  refine ⟨k,w,?_⟩
  change loc U f (f^k) • x = take M U f w
  rwa [map_pow]

theorem presentation : Module.FinitePresentation (Op.ring U) (Op.sections U M) := by
  have _ := finite M U
  have _ := Algebra.FiniteType.isNoetherianRing ℂ (Op.ring U)
  exact Module.finitePresentation_of_finite _ _

theorem local_flat (B : Frame.Basis M (Op.basic U f).val) :
    Module.Flat (Op.ring U) (LocalizedModule.Away f (Op.sections U M)) := by
  let _ := (loc U f).toRingHom.toAlgebra
  let _ := mod M U f
  let _ := IsScalarTower.of_compHom (Op.ring U) (Op.ring (Op.basic U f)) (Op.sections (Op.basic U f) M)
  have _ : IsLocalization.Away f (Op.ring (Op.basic U f)) := U.property.isLocalization_basicOpen f
  have _ := IsLocalization.flat (Op.ring (Op.basic U f)) (Submonoid.powers f)
  have _ := Module.Free.of_basis (B.frame le_rfl)
  have _ := Module.Flat.trans (Op.ring U) (Op.ring (Op.basic U f)) (Op.sections (Op.basic U f) M)
  have _ := localized M U f
  exact Module.Flat.of_linearEquiv (IsLocalizedModule.linearEquiv (Submonoid.powers f)
    (LocalizedModule.mkLinearMap (Submonoid.powers f) (Op.sections U M)) (link M U f))

theorem projective : Module.Projective (Op.ring U) (Op.sections U M) := by
  have _ := presentation M U
  obtain ⟨s,hs,h⟩ := principal M U
  have _ := Module.flat_of_localized_span _ _ _ hs fun i => local_flat M U _ (h _ i.prop).some
  exact Module.Flat.projective_of_finitePresentation

end f3loc

/-!
## Retractions on a principal cover
-/

section f3spread

open scoped AlgebraicGeometry Classical
open HodgeBundles MixedComparison
variable {X : Schemes.Space} {M N : X.left.Modules} [Smooth X.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (L : Part M) (U : Op X)
def Split := ∃ s : Op.sections U M →ₗ[Op.ring U] Op.sections U L.N, LeftInverse s (Map.app L.i U.val)

omit [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem split_basis (B : Frame.Basis M U.val) (h : Split L U) {V : Op X} (k : V ≤ U) : Split L V := by
  obtain ⟨r,hr⟩ := h
  let b := fun i => r (B.frame le_rfl i)
  let g := spread B b (show V.val ≤ U.val from k)
  have he (v : Op.sections U M) : g (restrict M k v) = restrict L.N k (r v) := by
    rw [← (B.frame le_rfl).sum_repr v]
    simp only [map_sum,map_smulₛₗ,on_basis,g,spread_eq]
    rfl
  have it : g.comp (Map.app L.i V.val) = LinearMap.id := by
    apply LinearMap.ext_on (spans L.N k)
    rintro _ ⟨v,rfl⟩
    change g (Map.app L.i _ (Stalk.cut L.N k v)) = _
    rw [← Map.cut]
    change g (restrict M k (Map.app L.i _ v)) = _
    rw [he,hr v]
    rfl
  exact ⟨g,fun v => LinearMap.congr_fun it v⟩

theorem split_cover : Ideal.span {f | Split L (Op.basic U f)} = ⊤ := by
  apply U.property.iSup_basicOpen_eq_self_iff.mp
  refine le_antisymm (iSup_le fun i => Op.basic_le U i.val) (fun x hx => ?_)
  obtain ⟨C,_,hc,_,r,hr⟩ := local_split L hx
  obtain ⟨f,hf,hf'⟩ := U.property.exists_basicOpen_le (⟨x,hc⟩ : C.U.val) hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f,split_basis L C.U C.basis ⟨r,hr⟩ hf⟩,hf'⟩

end f3spread

end
end SharpPeriods.SpecializationSheaf
