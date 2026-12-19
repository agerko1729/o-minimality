module

public import PeriodDeRham.Exterior
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.RingTheory.Etale.Kaehler

@[expose] public section

/-! # Pullback of differential forms along flat formally étale maps -/

noncomputable section
set_option autoImplicit false
open Function Set SharpPeriods.DeRham
open scoped Classical TensorProduct
namespace SharpPeriods.Localization

variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] (n : ℕ)

abbrev into : A →ₐ[K] B := IsScalarTower.toAlgHom K A B

def linear : Omega K A n →ₗ[A] Omega K B n where
  toFun := pull (into K A B) n
  map_add' := (pull (into K A B) n).map_add
  map_smul' c x := (pull_smul (into K A B) n c x).trans (IsScalarTower.algebraMap_smul B c _)

theorem linear_word (v : Word A n) :
    linear K A B n (symbol K v) = symbol K (algebraMap A B ∘ v) := pull_symbol _ _ _

abbrev wedgeAlg := ExteriorAlgebra A (One K A)

def includeForm : Omega K A n →ₗ[A] wedgeAlg K A :=
  (⋀[A]^n (One K A)).subtype.comp (asWedge K A n)

theorem include_inj : Injective (includeForm K A n) :=
  Subtype.val_injective.comp (exterior K A n).injective

theorem include_word (v : Word A n) :
    includeForm K A n (symbol K v) = ExteriorAlgebra.ιMulti A n (KaehlerDifferential.D K A ∘ v) := by
  rw [includeForm,LinearMap.comp_apply,asWedge_symbol]
  rfl

variable [Algebra.FormallyEtale A B]

abbrev kaehler := (KaehlerDifferential.isBaseChange_of_formallyEtale K A B).equiv

def backward : wedgeAlg K B →ₐ[B] B ⊗[A] wedgeAlg K A :=
  (ExteriorAlgebra.baseChangeEquiv A (One K A) B).symm.toAlgHom.comp
    (ExteriorAlgebra.map (kaehler K A B).symm.toLinearMap)

theorem backward_d (a : A) :
    backward K A B (ExteriorAlgebra.ι B (KaehlerDifferential.D K B (algebraMap A B a))) =
      1 ⊗ₜ[A] ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) := by
  have h : (kaehler K A B).symm (KaehlerDifferential.D K B (algebraMap A B a)) =
      1 ⊗ₜ[A] KaehlerDifferential.D K A a := by
    apply (kaehler K A B).injective
    rw [LinearEquiv.apply_symm_apply,kaehler,IsBaseChange.equiv_tmul,one_smul,KaehlerDifferential.map_D]
  rw [backward,AlgHom.comp_apply,ExteriorAlgebra.map_apply_ι,LinearEquiv.coe_coe,h]
  exact ExteriorAlgebra.baseChangeEquiv_symm_apply _ _ _ _ _

theorem backward_word (v : Word A n) :
    backward K A B (ExteriorAlgebra.ιMulti B n (KaehlerDifferential.D K B ∘ algebraMap A B ∘ v)) =
      1 ⊗ₜ[A] ExteriorAlgebra.ιMulti A n (KaehlerDifferential.D K A ∘ v) := by
  induction n with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply,ExteriorAlgebra.ιMulti_zero_apply,map_one];rfl
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_succ_apply,map_mul]
    change backward K A B (ExteriorAlgebra.ι B (KaehlerDifferential.D K B (algebraMap A B (v 0)))) *
      backward K A B (ExteriorAlgebra.ιMulti B n (KaehlerDifferential.D K B ∘ algebraMap A B ∘ Fin.tail v)) = _
    rw [backward_d,ih,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    rfl

theorem backward_pull (x : Omega K A n) :
    backward K A B (includeForm K B n (linear K A B n x)) = 1 ⊗ₜ[A] includeForm K A n x := by
  let L := ((backward K A B).toLinearMap.comp (includeForm K B n)).restrictScalars A
  have h : L.comp (linear K A B n) = (TensorProduct.mk A B (wedgeAlg K A) 1).comp (includeForm K A n) := by
    refine DeRham.ext K fun v => ?_
    change backward K A B (includeForm K B n (linear K A B n (symbol K v))) = 1 ⊗ₜ[A] includeForm K A n (symbol K v)
    rw [linear_word,include_word,include_word,backward_word]
  exact DFunLike.congr_fun h x

theorem injective [Module.Flat A B] : Injective ((linear K A B n).liftBaseChange B) := by
  have he (x : B ⊗[A] Omega K A n) :
      backward K A B (includeForm K B n ((linear K A B n).liftBaseChange B x)) =
        (includeForm K A n).lTensor B x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul b x =>
      rw [LinearMap.liftBaseChange_tmul,map_smul,map_smul,backward_pull,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rfl
  intro x y h
  apply Module.Flat.lTensor_preserves_injective_linearMap (M:=B) _ (include_inj K A n)
  rw [← he,← he,h]

end SharpPeriods.Localization


end

/-! # The localized modules of algebraic forms -/

noncomputable section
set_option autoImplicit false
open Function Set SharpPeriods.DeRham
open scoped Classical TensorProduct
namespace SharpPeriods.Localization

variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] (n : ℕ)

section Etale

variable [Algebra.FormallyEtale A B]

theorem span_d : Submodule.span B (Set.range (KaehlerDifferential.D K B ∘ algebraMap A B)) = ⊤ := by
  let P := Submodule.span B (Set.range (KaehlerDifferential.D K B ∘ algebraMap A B))
  have he : ⊤ ≤ (P.restrictScalars A).comap (KaehlerDifferential.map K K A B) := by
    rw [← KaehlerDifferential.span_range_derivation K A,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    change KaehlerDifferential.map K K A B (KaehlerDifferential.D K A x) ∈ P
    rw [KaehlerDifferential.map_D]
    exact Submodule.subset_span (mem_range_self x)
  apply top_unique
  intro x _
  exact (KaehlerDifferential.isBaseChange_of_formallyEtale K A B).inductionOn (motive := (· ∈ P)) x
    (fun _ => he Submodule.mem_top) (fun a _ => P.smul_mem a) (fun _ _ => P.add_mem)

theorem surjective : Surjective ((linear K A B n).liftBaseChange B) := by
  let e := exterior K B n
  let f := e.toLinearMap.comp ((linear K A B n).liftBaseChange B)
  have he : f.range = ⊤ := by
    apply top_unique
    rw [← exteriorPower.ιMulti_span_of_span B n (One K B) (span_d K A B),Submodule.span_le]
    rintro _ ⟨u,hu,rfl⟩
    choose v hv using fun i => hu (Set.mem_range_self i)
    refine ⟨1 ⊗ₜ[A] symbol K v,?_⟩
    simp only [f,e,LinearMap.comp_apply,LinearMap.liftBaseChange_tmul,one_smul,linear_word,LinearEquiv.coe_coe,
      exterior_symbol,onWords]
    exact congrArg _ (funext hv)
  intro x
  obtain ⟨y,hy⟩ := LinearMap.range_eq_top.mp he (e x)
  exact ⟨y,e.injective hy⟩

theorem etale [Module.Flat A B] : IsBaseChange B (linear K A B n) := by
  let e := LinearEquiv.ofBijective _ ⟨injective K A B n,surjective K A B n⟩
  apply IsBaseChange.of_equiv e
  intro x
  change (linear K A B n).liftBaseChange B (1 ⊗ₜ[A] x) = _
  rw [LinearMap.liftBaseChange_tmul,one_smul]

end Etale

theorem localized (S : Submonoid A) [IsLocalization S B] : IsLocalizedModule S (linear K A B n) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ:=B) S
  have := IsLocalization.flat B S
  exact (isLocalizedModule_iff_isBaseChange S B _).mpr (etale K A B n)

end SharpPeriods.Localization
