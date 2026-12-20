module

public import PeriodRelativeBetti.IntegralChains

@[expose] public section

/-!
# Free integral coordinates for the functor of singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology Cycles
open Cycles.Chains (Simp simplexEquiv)
open scoped Classical

namespace IntegralChains

abbrev integralFunctor : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor _).obj Z

abbrev singular (n : ℕ) := integralFunctor ⋙ HomologicalComplex.homologyFunctor _ _ n

abbrev complex (X : Type) [TopologicalSpace X] := (Chains.ss X).chainComplex Z

abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) := (complex X).homology n

def FiniteType (X : Type) [TopologicalSpace X] : Prop := ∀ n, Module.Finite ℤ (H X n)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

def inclusion (σ : Simp X n) : Z ⟶ (complex X).X n := (Chains.ss X).ιChainComplex ((simplexEquiv X n).symm σ)

def encode (X : Type) [TopologicalSpace X] (n : ℕ) : Chain X n →ₗ[ℤ] (complex X).X n :=
  Finsupp.linearCombination ℤ fun σ => inclusion σ (1 : ℤ)

@[simp] theorem encode_atom (σ : Simp X n) : encode X n (atom σ) = inclusion σ (1 : ℤ) := by
  rw [encode,atom,Finsupp.linearCombination_single]
  exact ((complex X).X n).isModule.one_smul _

def decode (X : Type) [TopologicalSpace X] (n : ℕ) : (complex X).X n ⟶ ModuleCat.of ℤ (Chain X n) :=
  Sigma.desc (fun i => ModuleCat.ofHom (Finsupp.lsingle (simplexEquiv X n i)))

theorem inclusion_decode (σ : Simp X n) : inclusion σ ≫ decode X n = ModuleCat.ofHom (Finsupp.lsingle σ) := by
  unfold inclusion decode SSet.ιChainComplex
  rw [Sigma.ι_comp_desc,Equiv.apply_symm_apply]

theorem decode_encode (c : Chain X n) : decode X n (encode X n c) = c := by
  have h : (decode X n).hom.comp (encode X n) = LinearMap.id := by
    refine ext_atoms fun σ => ?_
    rw [LinearMap.comp_apply,encode_atom]
    exact ConcreteCategory.congr_hom (inclusion_decode σ) (1 : ℤ)
  exact LinearMap.congr_fun h c

theorem encode_decode (c : (complex X).X n) : encode X n (decode X n c) = c := by
  have h : decode X n ≫ ModuleCat.ofHom (encode X n) = 𝟙 _ := by
    refine SSet.chainComplex_hom_ext fun i => ?_
    obtain ⟨σ,rfl⟩ := (simplexEquiv X n).symm.surjective i
    change inclusion σ ≫ decode X n ≫ _ = inclusion σ ≫ _
    rw [← Category.assoc,inclusion_decode,Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change encode X n (Finsupp.single σ z) = (inclusion σ).hom z
    rw [← Finsupp.smul_single_one,map_zsmul,show Finsupp.single σ 1 = atom σ from rfl,encode_atom]
    exact (map_zsmul (inclusion σ).hom (show ℤ from z) 1).symm.trans (by simp)
  exact ConcreteCategory.congr_hom h c

theorem encode_bijective (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Bijective (encode X n) :=
  ⟨Function.LeftInverse.injective decode_encode,Function.RightInverse.surjective encode_decode⟩

theorem encode_map (f : C(X,Y)) (c : Chain X n) :
    encode Y n (mapping f n c) = (integralFunctor.map (TopCat.ofHom f)).f n (encode X n c) := by
  have h : (encode Y n).comp (mapping f n) =
      ((integralFunctor.map (TopCat.ofHom f)).f n).hom.comp (encode X n) := by
    refine ext_atoms fun σ => ?_
    change encode Y n (mapping f n (atom σ)) =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Z).f n (encode X n (atom σ))
    simp only [mapping,push_atom,encode_atom]
    exact (ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (Chains.ss X) (Chains.ss Y) (R := Z)
      (TopCat.toSSet.map (TopCat.ofHom f)) ((simplexEquiv X n).symm σ)) (1 : ℤ)).symm
  exact LinearMap.congr_fun h c

theorem encode_boundary (c : Chain X (n+1)) :
    encode X n (boundary X n c) = (complex X).d (n+1) n (encode X (n+1) c) := by
  have h : (encode X n).comp (boundary X n) = ((complex X).d (n+1) n).hom.comp (encode X (n+1)) := by
    refine ext_atoms fun σ => ?_
    simp only [LinearMap.comp_apply,bdry_atom,map_sum,map_zsmul,encode_atom]
    have hh := (Chains.ss X).ιChainComplex_d (R := Z) ((simplexEquiv X (n+1)).symm σ)
    simp only [Chains.encode_face] at hh
    have he := congrArg (fun k : Z ⟶ (complex X).X n => k.hom (1 : ℤ)) hh.symm
    simp only [ModuleCat.hom_sum,ModuleCat.hom_zsmul,ModuleCat.hom_comp,LinearMap.comp_apply,
      LinearMap.sum_apply] at he
    exact he
  exact LinearMap.congr_fun h c


end IntegralChains

end SharpPeriods.RelativeBetti
