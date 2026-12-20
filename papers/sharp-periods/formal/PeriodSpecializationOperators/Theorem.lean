module

public import PeriodSpecializationOperators.Uniform

@[expose] public section

/-!
# Noetherian families with scalar commutators and uniform prime bounds
-/

namespace SharpPeriods.SpecializationOperators

open Function

set_option autoImplicit false

noncomputable section

/-!
## Integral models of Weyl modules are Noetherian
-/

section oWeyl

open AlgebraicBundleGrowth

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  (P : Weyl K n M) (R : Subring K)

def restricted (i : Symbol n) : Module.End R M := (P.action i).restrictScalars R

def generators := Set.range (restricted P R)

theorem stable_iff (S : Submodule R M) : Stable (generators P R) S ↔ SpecializationCenter.Stable P R S := by
  constructor
  · intro h i
    exact h _ (Set.mem_range_self i)
  · rintro h _ ⟨i,rfl⟩
    exact h i

theorem compatible (f : Module.End R M) (hf : f ∈ generators P R)
    (g : Module.End R M) (hg : g ∈ generators P R) : Compatible f g := by
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨j,rfl⟩ := hg
  obtain ⟨c,hc⟩ := SpecializationCenter.bracket P i j
  refine ⟨c,fun v => ?_⟩
  rw [Int.cast_smul_eq_zsmul]
  exact DFunLike.congr_fun hc v

variable {P} (J : SpecializationCenter.Model P)

theorem model : Noetherian (generators P J.R) J.L := by
  have := J.generated.noetherian
  apply finite (Set.finite_range _) (compatible P J.R)
  obtain ⟨t,ht,he⟩ := J.finite
  exact ⟨t,ht,fun S hs => he S ((stable_iff P J.R _).mp hs)⟩

def submodel (S : Submodule J.R M) (h : S ≤ J.L) (hs : SpecializationCenter.Stable P J.R S) :
    SpecializationCenter.Model P where
  R := J.R
  generated := J.generated
  L := S
  stable := hs
  finite := by
    obtain ⟨t,ht,hg⟩ := model J S h ((stable_iff _ _ _).mpr hs)
    exact ⟨t,ht,fun U hu => hg U ((stable_iff _ _ _).mpr hu)⟩

end oWeyl

/-!
## Noetherian families with scalar commutators and uniform prime bounds
-/

section oClaims

structure Claims : Prop where
  finite : ∀ (R M : Type) [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (t : Set (Module.End R M)) (B : Submodule R M), t.Finite →
      (∀ f ∈ t, ∀ g ∈ t, Compatible f g) → Generated t B → Noetherian t B
  uniform : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (t : Set (Module.End R M)) (B : Submodule R M), Noetherian t B → Stable t B →
      ∀ F : ℕ → Submodule R M, Monotone F → (∀ k, F k ≤ B) → (∀ k, Stable t (F k)) →
        ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ k, primeFree (F k) B p

theorem verified : Claims where
  finite _ _ _ _ _ _ _ _ ht he hg := finite ht he hg
  uniform _ _ _ _ _ _ _ h hb F hm he hs := h.uniform hb F hm he hs

end oClaims

end
end SharpPeriods.SpecializationOperators
