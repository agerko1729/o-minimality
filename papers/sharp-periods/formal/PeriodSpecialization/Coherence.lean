module

public import PeriodSpecialization.Localization

@[expose] public section

/-!
# Coherence of the positive filtration after localization
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function


set_option autoImplicit false

noncomputable section

/-!
## Strict rational specialization of an extension
-/

section Strict

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The positive shift condition for left modules in the convention
where ∂ₜt has eigenvalue α on the graded piece at α. -/
structure Strict (t : R) (N : Type*) [AddCommGroup N] [Module R N] where
  H : Coherent R N
  V : ℚ → Submodule R N
  decreasing : Antitone V
  exhaustive : ∀ x : N, ∃ a, x ∈ V a
  shift : ∀ a, lower (V a) t ≤ V (a+1)
  strict : ∀ p a, 0 < a → H.F p ⊓ V (a+1) ≤ lower (H.F p ⊓ V a) t

namespace Strict

variable {t : R} (S : Strict t N)

theorem shifted {a : ℚ} {x : N} (hx : x ∈ S.V a) (j : ℕ) :
    t^j • x ∈ S.V (a+j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ',mul_smul,Nat.cast_succ,← add_assoc]
    exact S.shift _ (lower_mem _ _ ih)

theorem full (a : ℚ) : Full t (S.V a) := by
  intro x
  obtain ⟨b,hb⟩ := S.exhaustive x
  obtain ⟨n,hn⟩ := exists_nat_ge (a-b)
  exact ⟨n,S.decreasing (sub_le_iff_le_add'.mp hn) (S.shifted hb n)⟩

theorem divide {p : ℤ} {a : ℚ} (ha : 0 < a) (j : ℕ) :
    S.H.F p ⊓ S.V (a+j) ≤ lower (S.H.F p ⊓ S.V a) (t^j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,add_zero,pow_zero]
    exact fun _ hx => ⟨_,hx,one_smul _ _⟩
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := S.strict _ _ (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)) hx
    obtain ⟨z,hz,rfl⟩ := ih hy
    refine ⟨z,hz,?_⟩
    change t^(j+1) • z = t • t^j • z
    rw [pow_succ',mul_smul]

theorem positive_shift {a : ℚ} (ha : 0 < a) : S.V (a+1) = lower (S.V a) t := by
  refine le_antisymm ?_ (S.shift a)
  intro x hx
  obtain ⟨p,hp⟩ := S.H.exhaustive x
  obtain ⟨y,hy,he⟩ := S.strict p a ha ⟨hp,hx⟩
  exact ⟨y,hy.2,he⟩

variable {f : N →ₗ[R] M}

theorem full_image (h : Full t f.range) (a : ℚ) : Full t ((S.V a).map f) := by
  intro x
  obtain ⟨k,y,hy⟩ := h x
  obtain ⟨l,hl⟩ := S.full a y
  exact ⟨l+k,_,hl,by rw [map_smul,hy,pow_add,mul_smul]⟩

end Strict

end Strict

/-!
## Coherence of the positive filtration after localization
-/

section Finite

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {t : R} {f : N →ₗ[R] M}

theorem Puncture.cancel_power (h : Puncture t f) (j : ℕ) :
    Injective (fun x : M => t^j • x) := by
  induction j with
  | zero => simp only [pow_zero,one_smul]; exact injective_id
  | succ j ih =>
    simp only [pow_succ',mul_smul]
    exact h.cancel.comp ih

namespace Strict
variable (S : Strict t N) (h : Puncture t f)

include h in
/-- If Fₚ spans on the puncture, then for every α>0 the image of Vᵅ
comes from Fₚ∩Vᵅ. Boundary torsion need not vanish on the stalk. -/
theorem capture {p : ℤ} (hp : Full t ((S.H.F p).map f)) {a : ℚ} (ha : 0 < a) :
    (S.V a).map f = (S.H.F p ⊓ S.V a).map f := by
  refine le_antisymm ?_ (map_mono inf_le_right)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨j,hj⟩ := h.clear hp x
  obtain ⟨y,hy,he⟩ := S.divide ha j ⟨hj,S.shifted hx j⟩
  change t^j • y = t^j • x at he
  refine ⟨y,hy,h.cancel_power j ?_⟩
  exact (map_smul f _ _).symm.trans ((congrArg f he).trans (map_smul f _ _))

include h in
theorem finite [IsNoetherianRing R] (hr : FiniteOn t M) {a : ℚ} (ha : 0 < a) :
    ((S.V a).map f).FG := by
  obtain ⟨p,hp⟩ := S.H.generically_full h.dense hr
  rw [S.capture h hp ha]
  exact ((S.H.finite p).of_le inf_le_left).map f

theorem image_shift {a : ℚ} (ha : 0 < a) :
    (S.V (a+1)).map f = lower ((S.V a).map f) t := by
  rw [S.positive_shift ha]
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(map_smul f _ _).symm⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,lower_mem _ _ hx,map_smul f _ _⟩

end Strict

end Finite

end
end SharpPeriods.Specialization
