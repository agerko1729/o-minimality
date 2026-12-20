module

public import PeriodSpecializationRoots.Theorem

@[expose] public section

/-!
# Finite generation of the normalized steps
-/

namespace SharpPeriods.SpecializationCanonical

open Set Function AlgebraicBundleGrowth SpecializationGraded SpecializationInitial SpecializationRoots SpecializationTails SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## Noetherianity under adjoining a normal coordinate
-/

section cShift

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
  {X : Module.End K M} {t : Set (Module.End K M)} {B : Submodule K M}

/-- Tangential generators commute with the normal coordinate. The
normal Euler action translates by a scalar when passing the coordinate. -/
def Translates (X : Module.End K M) (t : Set (Module.End K M)) :=
  ∀ f ∈ t, ∀ k : ℕ, ∃ a : K, ∀ v, f ((X^k) v) = (X^k) (f v) + a • (X^k) v

variable (h : Translates X t) (hf : SpecializationOperators.Stable t B)
include h hf

theorem flags (k : ℕ) : SpecializationOperators.Stable t (flag X B k) := by
  induction k with
  | zero => rintro f _ v (rfl : v=0); simp [flag]
  | succ k ih =>
    have hs : SpecializationOperators.Stable t (B.map (X^k)) := by
      rintro f he _ ⟨v,hv,rfl⟩
      obtain ⟨a,ha⟩ := h _ he k
      exact ⟨f v + a • v,B.add_mem (hf _ he _ hv) (B.smul_mem a hv),by rw [map_add,map_smul,ha]⟩
    exact hs.sup ih

theorem entire : SpecializationOperators.Stable (insert X t) (⨆ k, flag X B k) := by
  rintro f (rfl|he)
  · change (⨆ k, flag f B k) ≤ (⨆ k, flag f B k).comap f
    exact iSup_le fun j _ hx => (le_iSup (flag f B) (j+1)) (SpecializationOperators.step f B j hx)
  · exact (SpecializationOperators.Stable.iSup (flags h hf)) _ he

theorem leading {S : Submodule K M} (hs : SpecializationOperators.Stable (insert X t) S) (k : ℕ) :
    SpecializationOperators.Stable t (lead X B S k) := by
  rintro f he v ⟨hv,hp⟩
  obtain ⟨a,ha⟩ := h _ he k
  have h₁ := (hs.mono (Set.subset_insert X t)).sup (flags h hf k) f he _ hp
  have hh := (S ⊔ flag X B k).sub_mem h₁ ((S ⊔ flag X B k).smul_mem a hp)
  rw [ha,add_sub_cancel_right] at hh
  exact ⟨hf _ he _ hv,hh⟩

theorem adjoin (he : Noetherian t B) : Noetherian (insert X t) (⨆ k, flag X B k) := by
  apply SpecializationOperators.noetherian
  intro S hm hs ht
  obtain ⟨l,hl⟩ := he.grid (fun i j => lead X B (S i) j) (fun i => increasing (ht i))
    (fun _ _ _ h => inf_le_inf_left _ (Submodule.comap_mono (sup_le_sup_right (hm h) _)))
    (fun _ _ => inf_le_left) (fun i j => leading h hf (ht i) j)
  refine ⟨l,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := (Submodule.mem_iSup_of_directed _ (mono X B).directed_le).mp (hs (l+1) hx)
  exact compare (hm (Nat.le_succ l)) (hl (l+1)) k ⟨hx,hk⟩

end cShift

/-!
## Differential operators preserving powers of the normal ideal
-/

section cTangent

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

/-- These generate the order-zero ring of the normal filtration.
The generator of the Euler algebra here is minus ∂ₜ t. -/
def zero := insert (P.x 0) (base P K)

theorem pass (f : Module.End K M) (hf : f ∈ base P K) (j : ℤ) :
    ∃ a : K, ∀ v, f ((normal P K).shift j v) =
      (normal P K).shift j (f v) + a • (normal P K).shift j v := by
  rcases hf with rfl | hf
  · exact ⟨j,fun v => by rw [Int.cast_smul_eq_zsmul,(normal P K).weight]⟩
  refine ⟨0,fun v => ?_⟩
  rw [zero_smul,add_zero]
  exact DFunLike.congr_fun ((normal P K).move (free P K) hf j).eq v

theorem lower (k : ℕ) : (normal P K).shift (-(k:ℤ)) = (P.x 0)^k := by
  rw [Pair.down]; rfl

theorem translates : Translates (P.x 0) (base P K) := by
  intro f hf k
  simpa only [lower] using pass P f hf (-↑k)

theorem compatible (f : Module.End K M) (hf : f ∈ tangent P K)
    (g : Module.End K M) (hg : g ∈ tangent P K) : SpecializationOperators.Compatible f g := by
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨j,rfl⟩ := hg
  obtain ⟨c,hc⟩ := SpecializationCenter.bracket P.tail i j
  exact ⟨c,fun v => by rw [Int.cast_smul_eq_zsmul]; exact DFunLike.congr_fun hc v⟩

theorem noetherian {B : Submodule K M} (h : Generated (zero P) B) : Noetherian (zero P) B := by
  obtain ⟨w,_,hw⟩ := h
  let S := hull (base P K) w
  have hs : SpecializationOperators.Stable (base P K) S := stable_hull _ _
  have hn : Noetherian (base P K) S :=
    (normal P K).noetherian (free P K) (Set.finite_range _) (compatible P) (generated_hull _ _)
  let X := P.x 0
  have hg : B ≤ ⨆ j, flag X S j := hw _ (entire (translates P) hs)
    (fun v hv => (le_iSup (flag X S) 1) (SpecializationOperators.power X S 0 (inside _ _ _ hv)))
  exact fun U hu ha => adjoin (translates P) hs hn _ (hu.trans hg) ha

theorem strict {U : Submodule K M} (h : SpecializationOperators.Stable (base P K) U) (j : ℤ) :
    SpecializationOperators.Stable (base P K) (U.comap ((normal P K).shift j)) := by
  intro f hf v hv
  obtain ⟨a,ha⟩ := pass P f hf j
  have hh := U.sub_mem (h _ hf _ hv) (U.smul_mem a hv)
  rwa [ha,add_sub_cancel_right] at hh

end cTangent

/-!
## Finite generation of the normalized steps
-/

section cFinite

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

theorem bounded (c : Finset M) (j : ℤ) : Noetherian (zero P) ((generated P c).V j) := by
  let D := normal P K
  let S := hull (base P K) c
  let d := (Finset.Icc 0 (max 0 j)).biUnion (fun k => c.image (D.shift k))
  let U := hull (zero P) d
  have hg : SpecializationOperators.Stable (zero P) U := stable_hull _ _
  have hh : SpecializationOperators.Stable (base P K) U := hg.mono (Set.subset_insert _ _)
  have he (k : ℤ) (hk : k ∈ Finset.Icc 0 (max 0 j)) : S ≤ U.comap (D.shift k) := by
    refine hull_le _ _ (strict P hh k) fun v hv => ?_
    exact inside _ d _ (Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩)
  have hx : S ≤ U := he 0 (by simp)
  have hpow (k : ℕ) {v : M} (h : v ∈ U) : ((P.x 0)^k) v ∈ U := by
    induction k with
    | zero => exact h
    | succ k ih => rw [pow_succ']; exact hg _ (Set.mem_insert _ _) _ ih
  have hy : (generated P c).V j ≤ U := by
    refine iSup₂_le fun k hk => ?_
    rintro _ ⟨v,hv,rfl⟩
    by_cases h : 0 ≤ k
    · exact he k (Finset.mem_Icc.mpr ⟨h,hk.trans (le_max_right ..)⟩) hv
    rw [show k= -((-k).toNat:ℤ) by omega,lower]
    exact hpow _ (hx hv)
  exact fun S hS hs => noetherian P (generated_hull _ d) S (hS.trans hy) hs

variable {P}

theorem stable (A : PreV P 0) (a : ℚ) : SpecializationOperators.Stable (zero P) (A.V a) := by
  rintro f (rfl | rfl | ⟨s,rfl⟩) v hv
  · exact A.decreasing (by linarith) (A.x a hv)
  · have he := A.d _ (A.x a hv)
    change (normal P K).X (P.x 0 v) ∈ A.V a
    rw [SpecializationInitial.deriv,Submodule.neg_mem_iff]
    rwa [add_sub_cancel_right] at he
  have he := A.action (SpecializationPush.move s) a hv
  have hz : SpecializationEuler.grade 0 (SpecializationPush.move s) = 0 :=
    neg_eq_zero.mp (move_zero s)
  rw [hz,Int.cast_zero,add_zero] at he
  change (P.action ∘ SpecializationPush.move) s v ∈ _ at he
  rwa [SpecializationPush.lift_action] at he

theorem finite [CharZero K] (c : Finset M) (F : Data (generated P c)) (a : ℚ) :
    Generated (zero P) (F.normalize.V a) := by
  obtain ⟨j,hj⟩ := F.level a
  exact bounded P c j _ hj (stable F.normalize a)

end cFinite

end
end SharpPeriods.SpecializationCanonical
