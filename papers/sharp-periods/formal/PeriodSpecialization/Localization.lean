module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import PeriodNearby.Trait

@[expose] public section

/-!
# An exhaustive coherent filtration contains a generically full step
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function


set_option autoImplicit false

noncomputable section

/-!
## A finite generic fiber of the localization of a filtered stalk
-/

section Localize

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The localization may kill sections supported on the divisor. -/
structure Puncture (t : R) (f : N →ₗ[R] M) : Prop where
  dense : Full t f.range
  torsion : ∀ x : N, f x = 0 → ∃ j : ℕ, t^j • x = 0
  cancel : Injective (fun x : M => t • x)

theorem puncture (t : R) (f : N →ₗ[R] M) [IsLocalizedModule (Submonoid.powers t) f] :
    Puncture t f where
  dense x := by
    obtain ⟨⟨y,a⟩,hy⟩ := IsLocalizedModule.surj (Submonoid.powers t) f x
    obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp a.prop
    exact ⟨j,y,by rw [hj]; exact hy.symm⟩
  torsion x hx := by
    obtain ⟨a,ha⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers t)
      (hx.trans (map_zero f).symm)
    obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp a.prop
    exact ⟨j,by rw [hj]; exact ha.trans (smul_zero _)⟩
  cancel := IsLocalizedModule.smul_injective f (⟨t,Submonoid.mem_powers t⟩ : Submonoid.powers t)

theorem Puncture.clear {t : R} {f : N →ₗ[R] M} (h : Puncture t f)
    {P : Submodule R N} (hp : Full t (P.map f)) (x : N) :
    ∃ j : ℕ, t^j • x ∈ P := by
  obtain ⟨j,y,hy,he⟩ := hp (f x)
  obtain ⟨k,hk⟩ := h.torsion (t^j • x - y) (by rw [map_sub,map_smul,he,sub_self])
  rw [smul_sub,sub_eq_zero,← mul_smul,← pow_add] at hk
  exact ⟨k+j,hk.symm ▸ P.smul_mem _ hy⟩

/-- Finite rank after inverting the local parameter. -/
def FiniteOn (t : R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∃ P : Submodule R M, P.FG ∧ Full t P

variable {K : Type*} [Field K] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  [IsDiscreteValuationRing R] {t : R} (ht : Irreducible t)

include ht in
theorem finite_rows (r : ℕ) : FiniteOn t (Row K r) := by
  obtain ⟨n,u,hu⟩ := Module.Finite.exists_fin (R := K) (M := Row K r)
  refine ⟨span R (Set.range u),fg_iff_exists_fin_generating_family.mpr ⟨n,u,rfl⟩,
    full_of_span _ ht (top_unique ?_)⟩
  rw [← hu]
  exact span_mono subset_span

end Localize

/-!
## An exhaustive coherent filtration contains a generically full step
-/

section Hodge

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Only coherence and exhaustiveness of the order filtration are needed. -/
structure Coherent (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N] where
  F : ℤ → Submodule R N
  increasing : Monotone F
  finite : ∀ p, (F p).FG
  exhaustive : ∀ x : N, ∃ p, x ∈ F p

theorem Coherent.generically_full (H : Coherent R N) {t : R} {f : N →ₗ[R] M}
    (hd : Full t f.range) (hf : FiniteOn t M) : ∃ p, Full t ((H.F p).map f) := by
  obtain ⟨P,hP,hfull⟩ := hf
  obtain ⟨n,v,hv⟩ := fg_iff_exists_fin_generating_family.mp hP
  choose k y hy using fun i => hd (v i)
  choose j hj using fun i => H.exhaustive (y i)
  obtain ⟨p,hp⟩ := (Set.finite_range j).bddAbove
  let a := Finset.univ.sup k
  have he : lower P (t^a) ≤ (H.F p).map f := by
    rw [lower,map_le_iff_le_comap,← hv,span_le]
    rintro _ ⟨i,rfl⟩
    change t^a • v i ∈ (H.F p).map f
    refine increase (m := k i) ?_ (Finset.le_sup (f := k) (Finset.mem_univ i))
    exact ⟨y i,H.increasing (hp (Set.mem_range_self i)) (hj i),hy i⟩
  refine ⟨p,fun x => ?_⟩
  obtain ⟨b,hb⟩ := hfull x
  exact ⟨a+b,by rw [pow_add,mul_smul]; exact he (lower_mem _ _ hb)⟩

end Hodge

end
end SharpPeriods.Specialization
