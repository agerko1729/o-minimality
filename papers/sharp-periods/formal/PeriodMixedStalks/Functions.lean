module

public import PeriodMixedStalks.Fiber

@[expose] public section

/-!
# Evaluating sections, scalar multiplication and basic open subsets
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles HodgeComparison AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} {U V : S.left.Opens}

abbrev scalar (x : Schemes.Point S) (h : Schemes.origin x ∈ U) := (Stalk.char x).comp (Stalk.scalar _ h)

theorem basic (x : Schemes.Point S) (h : Schemes.origin x ∈ U) (a : Γ(S.left,U)) :
    Schemes.origin x ∈ S.left.basicOpen a ↔ scalar x h a ≠ 0 := by
  rw [S.left.mem_basicOpen _ _ h]
  have he := IsLocalRing.mem_maximalIdeal (Stalk.scalar _ h a)
  rw [← kernel x] at he
  change scalar x h a = 0 ↔ ¬ IsUnit (Stalk.scalar _ h a) at he
  change IsUnit (Stalk.scalar _ h a) ↔ _
  exact not_iff_not.mp (he.symm.trans not_not.symm)

theorem restrict_scalar (x : Schemes.Point S) (k : V ≤ U) (h : Schemes.origin x ∈ V) (a : Γ(S.left,U)) :
    scalar x h (Stalk.cutRing k a) = scalar x (k h) a :=
  congrArg (Stalk.char x) (Stalk.scalar_cut _ k h a)

theorem restrict_value (x : Schemes.Point S) (k : V ≤ U) (h : Schemes.origin x ∈ V) (a : Γ(M,U)) :
    sectionValue (Stalk.cut M k a) x = sectionValue a x := LinearMap.ext fun b => b.restrict k h a

theorem multiple (x : Schemes.Point S) (h : Schemes.origin x ∈ U) (a : Γ(S.left,U)) (v : Γ(M,U)) :
    sectionValue (a • v) x = scalar x h a • sectionValue v x := by
  rw [← germ M x h,Stalk.germ_smul,map_smulₛₗ,germ]
  rfl

theorem eq_sections [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (v w : Γ(M,U)) (e : ∀ x, Schemes.origin x ∈ U → sectionValue v x = sectionValue w x) : v = w :=
  RationalMorphism.separates v w fun x h b => LinearMap.congr_fun (e x h) b

/-- Membership in any module of sections on an affine open can be
checked after multiplying by powers of a cover by basic functions. -/
theorem cleared (hU : IsAffineOpen U) (P : Submodule Γ(S.left,U) Γ(M,U)) (w : Γ(M,U))
    (h : ∀ s ∈ U, ∃ (a : Γ(S.left,U)) (n : ℕ), s ∈ S.left.basicOpen a ∧ a^n • w ∈ P) : w ∈ P := by
  have eq : P.colon {w} = ⊤ := by
    by_contra hn
    obtain ⟨I,hI,hi⟩ := Ideal.exists_le_maximal _ hn
    let z : PrimeSpectrum Γ(S.left,U) := ⟨I,hI.isPrime⟩
    obtain ⟨a,n,ha,he⟩ := h (hU.fromSpec z) (hU.range_fromSpec.subset ⟨z,rfl⟩)
    have hr : z ∈ hU.fromSpec ⁻¹ᵁ S.left.basicOpen a := ha
    rw [hU.fromSpec_preimage_basicOpen] at hr
    exact hr (hI.isPrime.mem_of_pow_mem n (hi (Submodule.mem_colon_singleton.mpr he)))
  have hm : (1 : Γ(S.left,U)) ∈ P.colon {w} := by rw [eq];trivial
  simpa only [one_smul] using Submodule.mem_colon_singleton.mp hm

end SharpPeriods.MixedStalks
