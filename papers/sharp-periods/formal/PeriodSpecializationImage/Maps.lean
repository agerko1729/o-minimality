module

public import PeriodSpecializationPush.Theorem

@[expose] public section

/-!
# Divisibility passes to subobjects and quotients
-/

namespace SharpPeriods.SpecializationImage

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## Direct and inverse images of arithmetic models
-/

section mModel

open scoped Classical

variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {n : ℕ} {P : Weyl K n M} {Q : Weyl K n N} (f : M →ₗ[K] N)
  (hf : AlgebraicBundlePush.Linear P Q f) {R : Subring K}
include hf

theorem image (S : Submodule R M) (hs : Stable P R S) : Stable Q R (S.map (f.restrictScalars R)) := by
  rintro i _ ⟨x,hx,rfl⟩
  exact ⟨_,hs i x hx,(hf i x).symm⟩

theorem inverse (S : Submodule R N) (hs : Stable Q R S) : Stable P R (S.comap (f.restrictScalars R)) := by
  intro i x hx
  change f (P.action i x) ∈ S
  rw [← hf]
  exact hs i _ hx

theorem forward (J : Model P) : ∃ L : Model Q, ∀ x ∈ J.L, f x ∈ L.L := by
  obtain ⟨t,_,ht⟩ := J.finite
  exact ⟨model Q J.R J.generated (t.image f),ht _ (inverse f hf _ (stable_hull Q _ _))
    (fun x hx => mem_hull Q _ _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))⟩

theorem backward (J : Model Q) : ∃ L : Model P, ∀ y ∈ J.L, y ∈ f.range → ∃ x ∈ L.L, f x = y := by
  let S := J.L ⊓ f.range.restrictScalars J.R
  have hs : Stable Q J.R S := by
    rintro i y ⟨hy,x,rfl⟩
    exact ⟨J.stable i _ hy,_,(hf i x).symm⟩
  let T := SpecializationOperators.submodel J S inf_le_left hs
  obtain ⟨t,ht,he⟩ := T.finite
  have hx (y : t) : ∃ x, f x = y.val := (ht _ y.prop).2
  choose x hx using hx
  let L := model P J.R J.generated (Finset.univ.image x)
  have h : S ≤ (hull P J.R (Finset.univ.image x)).map (f.restrictScalars J.R) := by
    apply he _ (image f hf _ (stable_hull P _ _))
    intro y hy
    let i : t := ⟨y,hy⟩
    exact ⟨x i,mem_hull P _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),hx i⟩
  exact ⟨L,fun _ hy hz => h ⟨hy,hz⟩⟩

end mModel

/-!
## Divisibility passes to subobjects and quotients
-/

section mMap

variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {n : ℕ} {P : Weyl K n M} {Q : Weyl K n N} (f : M →ₗ[K] N)
  (hf : AlgebraicBundlePush.Linear P Q f) {s : Expr K (Symbol n)}
include hf

theorem surject (hs : Surjective f) (h : Vanishes P s) : Vanishes Q s := by
  intro v
  obtain ⟨w,rfl⟩ := hs v
  obtain ⟨J,hj⟩ := h w
  obtain ⟨L,hl⟩ := forward f hf J
  refine ⟨L,hj.mono fun p hp hpr => ?_⟩
  obtain ⟨x,hx,he⟩ := hp hpr
  exact ⟨f x,hl _ hx,by rw [SpecializationPush.compose f hf,he,map_nsmul]⟩

theorem quotient (hs : Surjective f) (h : Criterion P) : Criterion Q := by
  intro e
  obtain ⟨a,k,h₁,h₂,h₃⟩ := h e
  exact ⟨a,k,h₁,h₂,surject f hf hs h₃⟩

variable [CharZero K]

theorem lift (h : Vanishes Q s) (v : M) :
    ∃ J : Model P, ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∃ w ∈ J.L, s.op P.action p v - p • w ∈ f.ker := by
  obtain ⟨L,hl⟩ := h (f v)
  obtain ⟨J,hj⟩ := backward f hf L
  refine ⟨J,hl.mono fun p hp hpr => ?_⟩
  obtain ⟨u,hu,he⟩ := hp hpr
  rw [SpecializationPush.compose f hf] at he
  have hz : u ∈ f.range := by
    refine ⟨(p:K)⁻¹ • s.op P.action p v,?_⟩
    rw [map_smul,he,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hpr.ne_zero)]
  obtain ⟨w,hw,hh⟩ := hj u hu hz
  exact ⟨w,hw,by rw [LinearMap.mem_ker,map_sub,map_nsmul,hh,he,sub_self]⟩

theorem inject (hi : Injective f) (h : Vanishes Q s) : Vanishes P s := by
  intro v
  obtain ⟨J,hj⟩ := lift f hf h v
  refine ⟨J,hj.mono fun p hp hpr => ?_⟩
  obtain ⟨w,hw,he⟩ := hp hpr
  rw [LinearMap.ker_eq_bot.mpr hi,Submodule.mem_bot,sub_eq_zero] at he
  exact ⟨w,hw,he⟩

theorem submodule (hi : Injective f) (h : Criterion Q) : Criterion P := by
  intro e
  obtain ⟨a,k,h₁,h₂,h₃⟩ := h e
  exact ⟨a,k,h₁,h₂,inject f hf hi h₃⟩

end mMap

end
end SharpPeriods.SpecializationImage
