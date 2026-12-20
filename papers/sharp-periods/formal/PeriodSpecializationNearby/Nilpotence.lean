module

public import PeriodSpecializationNearby.Exact

@[expose] public section

/-!
# Naturality of the nilpotent operator
-/

namespace SharpPeriods.SpecializationNearby

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGrades

set_option autoImplicit false

noncomputable section

/-!
## The nilpotent part of the normal Euler action
-/

section nResidue

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable (a : ℚ)

def step (P : Weyl K (n+1) M) (a : ℚ) := factor (SpecializationEuler.euler P 0) (a-1)

theorem respects : Arrow A A a a (step P a) := by
  refine ⟨(A.toPreV.stable a).one _,?_⟩
  obtain ⟨b,_,hb⟩ := higher_step A a
  rw [hb]; exact (A.toPreV.stable b).one _

def residue := (respects A a).map

theorem vertical : P.tail.Invariant (step P a) := fun i =>
  ((SpecializationPush.invariant P i).mul_left (P.invariant i)).sub_left (Algebra.commutes ((a-1:ℚ):K) _)

theorem invariant : (piece A a).Invariant (residue A a) := by
  intro i
  have he : AlgebraicBundlePush.Linear (piece A a) (piece A a) (residue A a) :=
    (respects A a).linear (fun j v => DFunLike.congr_fun (vertical a j).symm.eq v)
  exact LinearMap.ext fun v => (he i v).symm

theorem step_stable (k : ℕ) : Arrow A A a a (step P a ^ k) := by
  induction k with
  | zero => exact ⟨fun _ h => h,fun _ h => h⟩
  | succ k ih =>
    rw [pow_succ']
    exact ⟨fun _ h => (respects A a).step (ih.step h),fun _ h => (respects A a).high (ih.high h)⟩

theorem iterate (k : ℕ) {v : M} (hv : v ∈ A.V a) :
    (residue A a ^ k) (mark A a v hv) = mark A a _ ((step_stable A a k).step hv) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow_succ',Module.End.mul_apply,ih]; rfl

end nResidue

/-!
## One nilpotence exponent suffices for each entire grade
-/

section nNil

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable (a : ℚ)

theorem base_commutes {f : Module.End K M} (h : f ∈ SpecializationInitial.base P K) :
    Commute (step P a) f := by
  rcases h with rfl | ⟨i,rfl⟩
  · have he : (SpecializationInitial.normal P K).E = -(SpecializationEuler.euler P 0 + 1) := by
      apply LinearMap.ext
      intro v
      have ht := sub_eq_iff_eq_add'.mp (P.dx_apply 0 0 v)
      rw [ite_eq_left rfl] at ht
      change (SpecializationInitial.normal P K).X (P.x 0 v) = -(P.x 0 (P.d 0 v) + v)
      rw [SpecializationInitial.deriv,ht]
    rw [he]
    have hw : Commute (step P a) (SpecializationEuler.euler P 0) :=
      (Commute.refl _).sub_left (Algebra.commutes ((a-1:ℚ):K) _)
    exact (hw.add_right (.one_right _)).neg_right
  exact vertical a i

theorem uniform : ∃ k : ℕ, MapsTo (step P a ^ k) (A.V a) (above A a) := by
  let S := fun k : ℕ => A.V a ⊓ (above A a).comap (step P a ^ k)
  have hm : Monotone S := monotone_nat_of_le_succ fun k v hv => by
    refine ⟨hv.1,?_⟩
    rw [pow_succ']
    exact (respects A a).high hv.2
  have hs (k) : SpecializationOperators.Stable (zero P) (S k) := by
    intro f hf v hv
    refine ⟨A.stable _ f hf _ hv.1,?_⟩
    change (step P a ^ k) (f v) ∈ above A a
    rcases hf with rfl | h
    · exact (step_stable A a k).high (enter A (show a < a+1 by linarith) (A.toPreV.x a hv.1))
    rw [← Module.End.mul_apply,((base_commutes a h).pow_left k).eq,Module.End.mul_apply]
    obtain ⟨b,_,hb⟩ := higher_step A a
    rw [hb]
    exact A.stable b f (.inr h) _ (hb ▸ (show (step P a ^ k) v ∈ above A a from hv.2))
  obtain ⟨k,hk⟩ := (A.noetherian a).stops S hm (fun _ => inf_le_left) hs
  refine ⟨k,fun v hv => ?_⟩
  obtain ⟨b,j,hb,hj⟩ := A.nil a v hv
  exact (hk j ⟨hv,enter A hb hj⟩).2

theorem nilpotent : IsNilpotent (residue A a) := by
  obtain ⟨k,hk⟩ := uniform A a
  refine ⟨k,LinearMap.ext fun w => ?_⟩
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  rw [iterate,LinearMap.zero_apply,zero_iff]
  exact hk hv

end nNil

/-!
## Naturality of the nilpotent operator
-/

section nNaturality

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K (n+1) N}
  (B : KM Q) {f : M →ₗ[K] N}

variable {a b : ℚ} (p : Arrow A B a b f)

theorem compatible (h : ∀ v, step Q b (f v) = f (step P a v)) :
    (residue B b).comp p.map = p.map.comp (residue A a) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  simp only [LinearMap.comp_apply,residue,Arrow.applies,h]

theorem natural [CharZero K] (hf : AlgebraicBundlePush.Linear P Q f) (c : ℚ) :
    (residue B c).comp (induced A B hf c) = (induced A B hf c).comp (residue A c) := by
  apply compatible
  intro v
  simp only [step,SpecializationRoots.eval,map_sub,map_smul,SpecializationEuler.intertwines _ _ _ _ hf]

end nNaturality

end
end SharpPeriods.SpecializationNearby
