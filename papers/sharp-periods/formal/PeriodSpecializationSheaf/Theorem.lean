module

public import PeriodSpecializationSheaf.Projective

@[expose] public section

/-!
# Graph specialization for sheaves on smooth complex schemes
-/

namespace SharpPeriods.SpecializationSheaf

open Set Function CategoryTheory AlgebraicGeometry AlgebraicBundle AlgebraicBundleFree.Presented

set_option autoImplicit false

noncomputable section

/-!
## Subbundles split on every smooth affine open
-/

section f3split

open scoped AlgebraicGeometry
open HodgeBundles
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (L : Part M) (U : Op X)

def factors := (LinearMap.lcomp (Op.ring U) (Op.sections U L.N) (Map.app L.i U.val)).range

theorem factor_power (f : Op.ring U) (h : Split L (Op.basic U f)) : ∃ n,f^n • LinearMap.id ∈ factors L U := by
  obtain ⟨s,hs⟩ := h
  let _ := mod L.N U f
  have _ := presentation M U
  have _ := localized L.N U f
  let g : Op.sections U M →ₗ[Op.ring U] Op.sections (Op.basic U f) L.N :=
    { toFun := fun v => s (take M U f v)
      map_add' := fun _ _ => by rw [map_add,map_add]
      map_smul' := fun _ _ => by rw [scalar,map_smul];rfl }
  obtain ⟨r,⟨_,n,rfl⟩,hr⟩ :=
    Module.FinitePresentation.exists_lift_of_isLocalizedModule (Submonoid.powers f) (link L.N U f) g
  refine ⟨n+1,f • r,LinearMap.ext fun v => ?_⟩
  have hv : take L.N U f (r (Map.app L.i U.val v)) = take L.N U f (f^n • v) := by
    have he := LinearMap.congr_fun hr (Map.app L.i U.val v)
    change take L.N U f (r (Map.app L.i U.val v)) =
      loc U f (f^n) • s (Stalk.cut M _ (Map.app L.i U.val v)) at he
    rw [Map.cut,hs] at he
    rw [scalar,he]
    rfl
  change f • r (Map.app L.i U.val v) = f^(n+1) • v
  rw [pow_succ',mul_smul]
  exact times f hv

theorem split : Split L U := by
  obtain ⟨s,hs⟩ := (factors L U).mem_of_span_eq_top_of_smul_pow_mem _ (split_cover L U)
    LinearMap.id (fun i => factor_power L U _ i.prop)
  exact ⟨s,fun v => LinearMap.congr_fun hs v⟩

theorem kernel : ∃ p : Module.End (Op.ring U) (Op.sections U M),L.sections U = p.ker := by
  obtain ⟨s,hs⟩ := split L U
  let i := Map.app L.i U.val
  refine ⟨i.comp s - LinearMap.id,le_antisymm ?_ ?_⟩
  · rintro _ ⟨v,rfl⟩
    exact sub_eq_zero.mpr (congrArg i (hs v))
  intro v hv
  exact ⟨s v,sub_eq_zero.mp hv⟩

theorem saturated (g : Op.ring U) : SpecializationRelative.Saturated g (L.sections U) := by
  have _ := projective M U
  have _ := SpecializationAffine.reduced (R := Op.ring U)
  obtain ⟨p,hp⟩ := kernel L U
  rw [hp]
  exact SpecializationRelative.saturated_kernel g p

end f3split

/-!
## Canonical rational specialization on the smooth affine site
-/

section f3KM

open scoped AlgebraicGeometry
open SpecializationRelative
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
  (U : Op X) (g : Op.ring U)

def canonical : KM (F.affine U) g :=
  letI := finite M U
  SpecializationAffine.canonical g (F.affine U)

variable {F U g}
theorem uniform (A : KM (F.affine U) g) : Uniform A := by
  have _ := finite M U
  exact SpecializationAffine.uniform A

variable {V : Op X} (k : V ≤ U)

omit [Smooth X.hom] in
theorem etale : (Op.res U V k).toRingHom.FormallyEtale := by
  let _ := (Op.res U V k).toRingHom.toAlgebra
  have _ : Algebra.Etale (Op.ring U) (Op.ring V) := RingHom.etale_algebraMap.mp (Op.etale U V k)
  exact RingHom.formallyEtale_algebraMap.mpr inferInstance

theorem localizes (A : KM (F.affine U) g) (B : KM (F.affine V) (Op.res U V k g)) (a : ℚ) :
    SpecializationBaseChange.change (restrict M k) (A.V a) = B.V a := by
  have _ := finite M U
  have _ := finite M V
  exact (SpecializationBaseChange.natural (restrict M k) (SpecializationAffine.functions g)
    a A B (SpecializationAffine.functions_uniform _) (etale k) rfl).2 (spans M k)

theorem localizes_above (A : KM (F.affine U) g) (B : KM (F.affine V) (Op.res U V k g)) (a : ℚ) :
    SpecializationBaseChange.change (restrict M k) (above A a) = above B a := by
  obtain ⟨b,hb,he⟩ := gap A a
  obtain ⟨c,hc,he'⟩ := gap B a
  let d := min b c
  have hm : a < d := lt_min hb hc
  have h : above A a = A.V d := le_antisymm (he.le.trans (A.decreasing (min_le_left ..))) (enter A hm)
  have h' : above B a = B.V d := le_antisymm (he'.le.trans (B.decreasing (min_le_right ..))) (enter B hm)
  rw [h,h',localizes k A B d]

end f3KM

/-!
## Graph specialization for sheaves on smooth complex schemes
-/

section f3Claims

open scoped AlgebraicGeometry
open SpecializationRelative
structure Claims : Prop where
  affine : SpecializationAffine.Claims
  sections : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (U : Op X),
    Module.Finite (Op.ring U) (Op.sections U M) ∧ Module.Projective (Op.ring U) (Op.sections U M) ∧
      ∀ L : HodgeBundles.Part M, Split L U ∧ ∀ g : Op.ring U,Saturated g (L.sections U)
  site : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
    (U V : Op X) (k : V ≤ U) (g : Op.ring U) (A : KM (F.affine U) g)
    (B : KM (F.affine V) (Op.res U V k g)),
    Uniform A ∧ A.V = (canonical F U g).V ∧ ∀ a,
      SpecializationBaseChange.change (restrict M k) (A.V a) = B.V a ∧
      SpecializationBaseChange.change (restrict M k) (above A a) = above B a

theorem verified : Claims where
  affine := SpecializationAffine.verified
  sections _ M _ _ _ U := ⟨finite M U,projective M U,fun L => ⟨split L U,saturated L U⟩⟩
  site _ _ _ _ _ _ _ _ k _ A B := ⟨uniform A,unique _ _,fun a => ⟨localizes k A B a,localizes_above k A B a⟩⟩

end f3Claims

end
end SharpPeriods.SpecializationSheaf
