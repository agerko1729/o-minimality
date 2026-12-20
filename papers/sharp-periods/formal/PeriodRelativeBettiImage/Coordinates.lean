module

public import PeriodRelativeBettiImage.Opens

@[expose] public section

/-!
# Coordinates of relative singular cochains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopologicalSpace Opposite Cycles.Transport Cycles.Chains

variable {X : TopCat.{0}} (Z : Set X) {U W : Opens X} {n : ℕ}

theorem factor {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (v : M →ₗ[ℂ] ℂ) (h : f.ker ≤ v.ker) :
    ∃ b : N →ₗ[ℂ] ℂ, b.comp f = v := by
  obtain ⟨a,ha⟩ := Principal.through f v h
  obtain ⟨b,hb⟩ := a.exists_extend
  exact ⟨b,LinearMap.ext fun x => (LinearMap.congr_fun hb (f.rangeRestrict x)).trans
    (LinearMap.congr_fun ha x)⟩

def test (a : co Z U n) : Chain U n →ₗ[ℂ] ℂ := a.comp (rel (sub Z U) n)

def value (a : co Z U n) (σ : Simp U n) := test Z a (atom σ)

theorem test_ext {a b : co Z U n} (h : test Z a = test Z b) : a = b := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c,rfl⟩ := rel_surjective (sub Z U) n x
  exact LinearMap.congr_fun h c

theorem value_ext {a b : co Z U n} (h : ∀ σ, value Z a σ = value Z b σ) : a = b :=
  test_ext Z (ext_atoms h)

theorem vanish (a : co Z U n) {σ : Simp U n} (h : σ ∈ within (sub Z U) n) :
    value Z a σ = 0 := by
  change a (rel (sub Z U) n (atom σ)) = 0
  rw [(rel_eq_zero _ _ _).mpr (supported_atom h),map_zero]

theorem test_surj (v : Chain U n →ₗ[ℂ] ℂ)
    (h : supports (within (sub Z U) n) ≤ v.ker) : ∃ a : co Z U n, test Z a = v :=
  factor _ _ (fun c hc => h ((rel_eq_zero _ _ c).mp hc))

theorem values (v : Simp U n → ℂ) (h : ∀ σ ∈ within (sub Z U) n, v σ = 0) :
    ∃ a : co Z U n, ∀ σ, value Z a σ = v σ := by
  obtain ⟨a,ha⟩ := test_surj Z (Cycles.Chains.extend v) (fun _ hc =>
    supported_ext (g := 0) (fun σ hσ => (extend_atom v σ).trans (h σ hσ)) hc)
  exact ⟨a,fun σ => (LinearMap.congr_fun ha _).trans (extend_atom _ _)⟩

theorem d_test (a : co Z U n) (c : Chain U (n+1)) :
    test Z (d Z n (n+1) a) c = test Z a (boundary U n c) :=
  congrArg a (rel_boundary (sub Z U) n c).symm

def entry (h : U ≤ W) : C(U,W) := ⟨fun x => ⟨x.val,h x.property⟩,
  continuous_subtype_val.subtype_mk _⟩

theorem res_test (h : U ≤ W) (a : co Z W n) (c : Chain U n) :
    test Z (res Z h n a) c = test Z a (mapping (entry h) n c) := by
  have e := HomologicalComplex.congr_hom (proj_natural C (singularPairs.map (inclusion Z h))) n
  unfold test rel
  simp only [LinearMap.comp_apply,encode_map]
  exact congrArg a (ConcreteCategory.congr_hom e (encode U n c)).symm

theorem res_value (h : U ≤ W) (a : co Z W n) (σ : Simp U n) :
    value Z (res Z h n a) σ = value Z a ((entry h).comp σ) := by
  rw [value,res_test,mapping_atom,value]

end SharpPeriods.RelativeBetti.Image
