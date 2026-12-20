module

public import PeriodTransverseSpecialization.Pullback

@[expose] public section

/-!
# Generation of algebraic sections tested against solution fibers
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Fiber functionals on affine sections and on stalks
-/

section t9dual

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
variable {X : Schemes.Space} [Smooth X.hom] (M : X.left.Modules)
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (U : Op X) {x : Schemes.Point X} (hx : x ∈ Op.locus U)
open SpecializationSheaf
omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem dual_scalar (t : Dual M x) (a : Op.ring U) (v : Op.sections U M) :
    t.eval (a • v) = Op.char U hx a * t.eval v := by
  simpa only [Fintype.sum_unique,Op.value_eq U _ hx] using
    t.linear U hx (fun _ : Unit => a) (fun _ => v)

theorem dual_factor (θ : Op.sections U M →+ ℂ) (hθ : ∀a v,θ (a • v)=Op.char U hx a * θ v) :
    ∃t : Dual M x,∀v,t.eval v=θ v := by
  obtain ⟨O,hO,⟨B⟩⟩ := Frame.local_basis M (Schemes.origin x)
  obtain ⟨f,hf,hfx⟩ := U.property.exists_basicOpen_le (⟨Schemes.origin x,hO⟩ : O) hx
  let V := Op.basic U f
  let E : Frame.Basis M V.val := B.restrict hf
  let _ := (loc U f).toRingHom.toAlgebra
  let _ := mod M U f
  let _ := IsScalarTower.of_compHom (Op.ring U) (Op.ring V) (Op.sections V M)
  have _ : IsLocalization.Away f (Op.ring V) := U.property.isLocalization_basicOpen f
  have _ := localized M U f
  let z := IsLocalizedModule.isBaseChange (Submonoid.powers f) (Op.ring V) (link M U f)
  let _ := (Op.char U hx).toRingHom.toAlgebra
  let _ := (Op.char V hfx).toRingHom.toAlgebra
  have _ : IsScalarTower (Op.ring U) (Op.ring V) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (DFunLike.congr_fun (Op.char_res U V (Op.basic_le U f) hfx) a).symm
  let ℓ : Op.sections U M →ₗ[Op.ring U] ℂ := { θ with map_smul' := hθ }
  let σ : Op.sections V M →ₗ[Op.ring V] ℂ := z.lift ℓ
  let t := Dual.extend V hfx E fun i => σ (E.frame le_rfl i)
  have he (v : Op.sections V M) : t.eval v = σ v := by
    rw [Dual.coordinates t V hfx E,show t.vec V E = _ from Dual.vec_extend _ _ _ _]
    conv_rhs => rw [← (E.frame le_rfl).sum_repr v,map_sum]
    simp only [Op.value_eq V _ hfx,map_smul]
    rfl
  refine ⟨t,fun v => (t.restrict (Op.basic_le U f) hfx v).symm.trans ((he _).trans ?_)⟩
  exact LinearMap.congr_fun (z.lift_comp ℓ) v

include hx in
theorem dual_end (k : Module.End (Op.ring U) (Op.sections U M)) (b : Dual M x) :
    ∃ t : Dual M x,∀v,t.eval v=b.eval (k v) := by
  apply dual_factor M U hx ((Dual.evalMap b U.val).comp k.toAddMonoidHom)
  intro a v
  change b.eval (k (a • v)) = Op.char U hx a * b.eval (k v)
  rw [map_smul,dual_scalar M U hx]

theorem dual_component (k : Op.sections U M →ₗ[Op.ring U] Op.ring U) :
    ∃ t : Dual M x,∀v,t.eval v=Op.char U hx (k v) := by
  apply dual_factor M U hx ((Op.char U hx).toAddMonoidHom.comp k.toAddMonoidHom)
  intro a v
  change Op.char U hx (k (a • v))=Op.char U hx a * Op.char U hx (k v)
  rw [map_smul,smul_eq_mul,map_mul]

end t9dual

/-!
## Generation of algebraic sections tested against solution fibers
-/

section t9detect

variable {R L : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
  [AddCommGroup L] [Module R L] [Module.Finite R L]

theorem simple (Q : Submodule R L) (h : Q ≠ ⊤) : ∃ (p : R →ₐ[ℂ] ℂ) (θ : L →+ ℂ),
    Surjective θ ∧ (∀a v, θ (a • v) = p a * θ v) ∧ ∀ v∈Q, θ v=0 := by
  obtain ⟨K,hK,hq⟩ := (eq_top_or_exists_le_coatom Q).resolve_left h
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hK)
  have _ := hI
  let _ := Ideal.Quotient.field I
  let _ := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ I)
  let k := (AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ I))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))).symm
  let f := e.toLinearMap.comp K.mkQ
  refine ⟨k.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I),k.toAddMonoidHom.comp f.toAddMonoidHom,
    k.surjective.comp (e.surjective.comp K.mkQ_surjective),fun a v => ?_,fun v hv => ?_⟩
  · change k (f (a • v)) = k (Ideal.Quotient.mk I a) * k (f v)
    rw [map_smul,Algebra.smul_def,map_mul]
    rfl
  change k (e (K.mkQ v))=0
  rw [show K.mkQ v=0 from (Submodule.Quotient.mk_eq_zero K).mpr (hq hv),map_zero,map_zero]

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
variable {X : Schemes.Space} [Smooth X.hom] (M : X.left.Modules)
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (U : Op X) {x : Schemes.Point X} (hx : x ∈ Op.locus U)
theorem detect_top (Q : Submodule (Op.ring U) (Op.sections U M))
    (h : ∀x∈Op.locus U,∀t : Dual M x,(∀v∈Q,t.eval v=0) → t=0) : Q = ⊤ := by
  have _ := SpecializationSheaf.finite M U
  by_contra he
  obtain ⟨p,θ,hp,hr,ht⟩ := simple Q he
  have hw := Op.mem U p
  obtain ⟨t,hv⟩ := dual_factor M U hw θ (by rwa [Op.char_point])
  obtain ⟨v,he⟩ := hp 1
  rw [← hv,h _ hw t (fun v hw => (hv v).trans (ht v hw)),Dual.eq_germ _ _ hw,LinearMap.zero_apply] at he
  exact zero_ne_one he

include hx in
theorem detect_zero (t : Dual M x) (h : ∀v : Op.sections U M,t.eval v=0) : t=0 := by
  obtain ⟨O,hO,⟨B⟩⟩ := Frame.local_basis M (Schemes.origin x)
  obtain ⟨f,hf,hC⟩ := U.property.exists_basicOpen_le (⟨Schemes.origin x,hO⟩ : O) hx
  let V := Op.basic U f
  let E : Frame.Basis M V.val := B.restrict hf
  have k : V.val ≤ U.val := Op.basic_le U f
  have hw (v : Op.sections V M) : t.eval v=0 := by
    have he := SpecializationSheaf.spans M (show V ≤ U from k)
    have hw : v ∈ Submodule.span (Op.ring V) (range (SpecializationSheaf.restrict M (show V ≤ U from k))) :=
      he.ge Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z,rfl⟩ := hy
      exact (t.restrict k hC z).trans (h z)
    | zero => exact t.zero
    | add u v _ _ hu hv => exact (map_add (t.evalMap _) u v).trans (by change t.eval u+t.eval v=0;rw [hu,hv,add_zero])
    | smul c v _ hv => rw [dual_scalar M V hC,hv,mul_zero]
  apply Dual.injective V hC E
  funext i
  change t.eval (E.frame le_rfl i) = (0 : Dual M x).eval (E.frame le_rfl i)
  rw [hw,Dual.eq_germ _ _ (show Schemes.origin x ∈ V.val from hC),LinearMap.zero_apply]

end t9detect

end
end SharpPeriods.TransverseSpecialization
