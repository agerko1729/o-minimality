module

public import PeriodSpecializationCanonical.Division

@[expose] public section

/-!
# Strictness and uniqueness of rational specialization
-/

namespace SharpPeriods.SpecializationCanonical

open Set Function AlgebraicBundleGrowth SpecializationGraded SpecializationInitial SpecializationRoots SpecializationTails SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## Finite generation gives continuity in the normal filtration
-/

section cBounded

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K (n+1) N}
  (B : KM Q) {f : M →ₗ[K] N} (hf : AlgebraicBundlePush.Linear P Q f)

include hf
theorem shift_map (v : M) (k : ℕ) : ((Q.x 0)^k) (f v) = f (((P.x 0)^k) v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]; exact hf (.inl 0) _

theorem normal_map (v : M) : (normal Q K).E (f v) = f ((normal P K).E v) := by
  change (normal Q K).X (Q.x 0 (f v)) = f ((normal P K).X (P.x 0 v))
  rw [SpecializationInitial.deriv,SpecializationInitial.deriv,map_neg]
  exact congrArg Neg.neg ((congrArg (Q.d 0) (hf (.inl 0) v)).trans (hf (.inr 0) _))

theorem intertwine {g : Module.End K M} (hg : g ∈ zero P) :
    ∃ h ∈ zero Q, ∀ v,h (f v) = f (g v) := by
  rcases hg with rfl | rfl | ⟨s,rfl⟩
  · exact ⟨Q.x 0,.inl rfl,hf (.inl 0)⟩
  · exact ⟨(normal Q K).E,.inr (.inl rfl),normal_map hf⟩
  exact ⟨_,.inr (.inr ⟨s,rfl⟩),by have hx := hf (SpecializationPush.move s); cases s <;> exact hx⟩

theorem reverse {h : Module.End K N} (hh : h ∈ zero Q) :
    ∃ g ∈ zero P, ∀ v,h (f v) = f (g v) := by
  rcases hh with rfl | rfl | ⟨s,rfl⟩
  · exact ⟨P.x 0,.inl rfl,hf (.inl 0)⟩
  · exact ⟨(normal P K).E,.inr (.inl rfl),normal_map hf⟩
  exact ⟨_,.inr (.inr ⟨s,rfl⟩),by have hx := hf (SpecializationPush.move s); cases s <;> exact hx⟩

theorem pull {V : Submodule K N} (h : SpecializationOperators.Stable (zero Q) V) :
    SpecializationOperators.Stable (zero P) (V.comap f) := by
  intro g hg v hv
  obtain ⟨u,hu,he⟩ := intertwine hf hg
  change f (g v) ∈ V
  rw [← he]
  exact h u hu _ hv

theorem push {U : Submodule K M} (h : SpecializationOperators.Stable (zero P) U) :
    SpecializationOperators.Stable (zero Q) (U.map f) := by
  rintro g hg _ ⟨v,hv,rfl⟩
  obtain ⟨u,hu,he⟩ := reverse hf hg
  exact ⟨u v,h u hu _ hv,(he v).symm⟩

end cBounded

/-!
## Continuity of every differential module map
-/

section cCont

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K (n+1) N}
  (B : KM Q) {f : M →ₗ[K] N} (hf : AlgebraicBundlePush.Linear P Q f)

theorem common {U : Submodule K M} (hu : Generated (zero P) U) (C : ℚ → Submodule K M)
    (hc : Antitone C) (hs : ∀ a,SpecializationOperators.Stable (zero P) (C a))
    (h : ∀ v ∈ U,∃ a,v ∈ C a) : ∃ a,U ≤ C a := by
  have hg (s : Finset M) (ht : ∀ v ∈ s,v ∈ U) : ∃ a, ∀ v ∈ s,v ∈ C a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert v s _ ih =>
      obtain ⟨a,ha⟩ := ih (fun _ hv => ht _ (Finset.mem_insert_of_mem hv))
      obtain ⟨b,hb⟩ := h v (ht v (Finset.mem_insert_self ..))
      refine ⟨min a b,fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hc (min_le_right ..) hb
      exact hc (min_le_left ..) (ha u hu)
  obtain ⟨c,hc,he⟩ := hu
  obtain ⟨a,ha⟩ := hg c hc
  exact ⟨a,he _ (hs a) ha⟩

theorem raised (a : ℚ) (k : ℕ) : MapsTo ((P.x 0)^k) (A.V a) (A.V (a+k)) := by
  induction k with
  | zero => simp only [pow_zero,Nat.cast_zero,add_zero]; exact fun _ h => h
  | succ k ih =>
    rw [pow_succ',Nat.cast_succ,← add_assoc]
    exact fun _ h => A.toPreV.x _ (ih h)

include hf
theorem continuous : A.toPreV.Continuous B.toPreV f := by
  obtain ⟨b,hb⟩ := common (A.coherent 1) (fun a => (B.V a).comap f)
    (fun _ _ h => Submodule.comap_mono (B.decreasing h)) (fun a => pull hf (B.stable a))
    (fun v _ => B.exhaustive (f v))
  intro a
  obtain ⟨k,hk⟩ := exists_nat_gt (a-b)
  refine ⟨1+k,?_⟩
  rw [← A.powers zero_lt_one k]
  rintro _ ⟨v,hv,rfl⟩
  rw [← shift_map hf]
  exact B.decreasing (by linarith) (raised B b k (hb hv))

theorem preserves [CharZero K] : A.toPreV.Preserves B.toPreV f :=
  A.toPreV.preserves B.toPreV f (SpecializationEuler.intertwines P 0 Q f hf) (continuous A B hf)

end cCont

/-!
## Uniform division inside a differential image
-/

section cStab

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K (n+1) N}
  (B : KM Q) {f : M →ₗ[K] N} (hf : AlgebraicBundlePush.Linear P Q f)

theorem pull_power {U : Submodule K M} (h : SpecializationOperators.Stable (zero P) U) (k : ℕ) :
    SpecializationOperators.Stable (zero P) (U.comap ((P.x 0)^k)) := by
  rintro _ (rfl | hu) v hv
  · change ((P.x 0)^k) (P.x 0 v) ∈ U
    rw [← Module.End.mul_apply,← pow_succ,pow_succ']
    exact h _ (Set.mem_insert _ _) _ hv
  have hh := strict P (h.mono (Set.subset_insert _ _)) (-(k:ℤ))
  rw [lower] at hh
  exact hh _ hu v hv

include hf
theorem adic (a : ℚ) : ∃ b,f.range ⊓ B.V b ≤ (A.V a).map f := by
  let S := fun k : ℕ => B.V 1 ⊓ f.range.comap ((Q.x 0)^k)
  have hR : SpecializationOperators.Stable (zero Q) f.range := by
    rw [← Submodule.map_top]
    exact push hf (fun _ _ _ _ => Submodule.mem_top)
  have hs (k) : SpecializationOperators.Stable (zero Q) (S k) :=
    fun u hu v hv => ⟨B.stable _ u hu v hv.1,pull_power hR k u hu v hv.2⟩
  have hm : Monotone S := monotone_nat_of_le_succ fun k v hv => by
    refine ⟨hv.1,?_⟩
    change ((Q.x 0)^(k+1)) v ∈ f.range
    rw [pow_succ']
    exact hR _ (Set.mem_insert _ _) _ hv.2
  obtain ⟨k,hk⟩ := (B.noetherian 1).stops S hm (fun _ => inf_le_left) hs
  let C := fun c => ((A.V c).map f).comap ((Q.x 0)^k)
  have hg : ∀ v ∈ S k, ∃ c,v ∈ C c := by
    rintro v ⟨_,w,he⟩
    obtain ⟨c,hc⟩ := A.exhaustive w
    exact ⟨c,w,hc,he⟩
  obtain ⟨c,hc⟩ := common (B.noetherian 1 (S k) inf_le_left (hs k)) C
    (fun _ _ h => Submodule.comap_mono (Submodule.map_mono (A.decreasing h)))
    (fun i => pull_power (push hf (A.stable i)) k) hg
  obtain ⟨q,hq⟩ := exists_nat_gt (a-c)
  refine ⟨1+(q+k:ℕ),?_⟩
  rw [← B.powers zero_lt_one (q+k)]
  rintro _ ⟨h,v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := hc (hk (q+k) ⟨hv,h⟩)
  refine ⟨((P.x 0)^q) w,A.decreasing (by linarith) (raised A c q hw),?_⟩
  rw [← shift_map hf,he,pow_add]
  rfl

end cStab

/-!
## Strictness and uniqueness of rational specialization
-/

section cStrict

namespace KM
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K (n+1) N}
  (B : KM Q) {f : M →ₗ[K] N} (hf : AlgebraicBundlePush.Linear P Q f)

variable [CharZero K]
include hf

theorem strict (a : ℚ) : (A.V a).map f = f.range ⊓ B.V a := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,rfl⟩,preserves A B hf a hv⟩
  let U := (A.V a).map f
  let E := SpecializationEuler.euler P 0
  let G := SpecializationEuler.euler Q 0
  have he (v : M) : G (f v) = f (E v) := SpecializationEuler.intertwines P 0 Q f hf v
  have hu : SpecializationRoots.Stable G U := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,A.toPreV.stable a hv,(he v).symm⟩
  obtain ⟨b,hb⟩ := adic A B hf a
  rintro _ ⟨⟨v,rfl⟩,hv⟩
  have hw : f v ∈ relative hu (Ici (a-1)) := by
    obtain ⟨l,hl,hr⟩ := B.toPreV.interval a b hv
    exact ⟨l,fun c hc => (hl c hc).1,hb ⟨⟨product E l v,(SpecializationEuler.intertwine he _ v).symm⟩,hr⟩⟩
  obtain ⟨d,hd⟩ := A.exhaustive v
  obtain ⟨l,hl,hr⟩ := A.toPreV.interval d a hd
  exact exclude hu _ l (fun c hc => (hl c hc).2.not_ge) hw
    ⟨product E l v,hr,(SpecializationEuler.intertwine he _ v).symm⟩

theorem onto (h : Surjective f) (a : ℚ) : (A.V a).map f = B.V a := by
  rw [A.strict B hf,LinearMap.range_eq_top.mpr h,top_inf_eq]

theorem into (h : Injective f) (a : ℚ) : (B.V a).comap f = A.V a := by
  ext v
  refine ⟨fun hv => ?_,fun hv => preserves A B hf a hv⟩
  have ht : f v ∈ (A.V a).map f := by rw [A.strict B hf]; exact ⟨⟨v,rfl⟩,hv⟩
  obtain ⟨w,hw,he⟩ := ht
  rwa [h he] at hw

omit hf
theorem unique (C : KM P) : A.V = C.V := A.toPreV.unique
  (continuous A C (fun _ _ => rfl)) (continuous C A (fun _ _ => rfl))
end KM

end cStrict

end
end SharpPeriods.SpecializationCanonical
