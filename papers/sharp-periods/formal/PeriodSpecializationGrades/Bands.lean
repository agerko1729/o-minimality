module

public import PeriodSpecializationGrades.Degrees

@[expose] public section

/-!
# Tangential subquotients of bounded bands
-/

namespace SharpPeriods.SpecializationGrades

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## Euler weights bound the order of normal torsion
-/

section gWeights

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

theorem polynomial {j : ℤ} {v : M} (hv : v ∈ T.V j) (l : List ℚ) :
    product (SpecializationEuler.euler T.gr 0) l (T.mark j v) =
    T.mark j (product (SpecializationEuler.euler P 0) l v) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [first,first,Module.End.mul_apply,Module.End.mul_apply,ih,SpecializationRoots.eval,
      SpecializationRoots.eval,map_sub,map_smul,T.euler_mark ((show Stable _ _ from T.euler_stable j).all l hv)]

variable [CharZero K] (F : Data T)

theorem annihilator {j : ℤ} {v : T.Gr} (hv : v ∈ grade T j) :
    product (SpecializationEuler.euler T.gr 0) (F.values j) v = 0 := by
  obtain ⟨w,hw,rfl⟩ := hv
  rw [polynomial _ hw]
  have hm := F.move j hw
  exact (T.zero_iff (T.mono (sub_le_self j zero_le_one) hm)).mpr hm

theorem deep {j : ℤ} (h : ∀ c ∈ F.roots,(j:ℚ) ≤ c) {v : T.Gr} (hv : v ∈ grade T j)
    (he : T.gr.x 0 v = 0) : v = 0 := by
  let E := SpecializationEuler.euler T.gr 0
  have he' : factor E (-1) v = 0 := by
    have hh := sub_eq_iff_eq_add'.mp (T.gr.dx_apply 0 0 v)
    rw [he,map_zero,ite_eq_left rfl] at hh
    rw [SpecializationRoots.eval,Rat.cast_neg,Rat.cast_one,neg_one_smul,sub_neg_eq_add]
    exact hh.symm
  have hb : Stable E ⊥ := fun _ hx => by change _=0 at hx; rw [hx,map_zero]; exact Submodule.zero_mem _
  have hc : v ∈ relative hb (Ici 0) := by
    refine ⟨F.values j,?_,annihilator T F hv⟩
    rintro c hc
    obtain ⟨d,hd,rfl⟩ := F.range_values.mp hc
    exact sub_nonneg.mpr (h d hd)
  exact strip hb (c := -1) (by simp) hc he'

theorem deep_power {j : ℤ} (h : ∀ c ∈ F.roots,(j:ℚ) ≤ c) (k : ℕ)
    {v : T.Gr} (hv : v ∈ grade T j) (he : ((T.gr.x 0)^k) v = 0) : v = 0 := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply] at he
    exact ih (deep T F (fun c hc => (Int.cast_le.mpr (show j-k ≤ j by omega)).trans (h c hc))
      (steps T j k hv) he)

include F
theorem uniform (j : ℤ) : ∃ k : ℕ,grade T j ⊓ (evaluate T.gr).ker ≤ ((T.gr.x 0)^k).ker := by
  obtain ⟨b,hb⟩ := F.bounded
  obtain ⟨k,hk⟩ := exists_nat_gt (b+j)
  refine ⟨k,fun v h => ?_⟩
  obtain ⟨d,hd⟩ := killed T h.1 h.2
  refine deep_power T F (fun c hc => ?_) d (steps T j k h.1) ?_
  · push_cast
    linarith [(hb c hc).1]
  rw [← Module.End.mul_apply,← pow_add,add_comm d k,pow_add,Module.End.mul_apply,hd,map_zero]

theorem regular (h : Regular T.gr) (j : ℤ) : Supported T.gr.tail (grade T j) := by
  obtain ⟨k,hk⟩ := uniform T F j
  exact recover (horizontal T.gr) (grade_stable T j) (torsion _ h k) hk (restriction _ h)

end gWeights

/-!
## The whole of any finite band inherits both properties
-/

section gBand

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

theorem preserved (j : ℤ) : P.tail.Stable (T.V j) := fun i _ hv => (tail T j i hv).1

def quotient (j : ℤ) := P.tail.quotient (T.V j) (preserved T j)

def portion (k j : ℤ) := (T.V j).map (T.V k).mkQ

theorem image {N : Type} [AddCommGroup N] [Module K N] {q : ℕ} {G : Weyl K q M} {Q : Weyl K q N}
    {f : M →ₗ[K] N} (hf : AlgebraicBundlePush.Linear G Q f) {U : Submodule K M} (h : G.Stable U) :
    Q.Stable (U.map f) := by
  rintro i _ ⟨v,hv,rfl⟩
  exact ⟨_,h i _ hv,(hf i v).symm⟩

theorem stable (k j : ℤ) : (quotient T k).Stable (portion T k j) :=
  image (P.tail.act_quotient _ _) (preserved T j)

variable [CharZero K] (F : Data T) (h : Regular T.gr)
include F h

theorem extend {k j : ℤ} (hk : k < j) (he : Supported (quotient T k) (portion T k (j-1))) :
    Supported (quotient T k) (portion T k j) := by
  have hz : T.V k ≤ (T.mark j).ker := fun _ hv => (T.zero_iff (T.mono hk.le hv)).mpr (T.mono (by omega) hv)
  let f := (T.V k).liftQ (T.mark j) hz
  refine transfer (f := f) (stable T k j) he (regular T F h j) ?_ ?_ ?_
  · rintro i _ ⟨v,hv,rfl⟩
    rw [quotient,Weyl.act_quotient]
    exact (tail T j i hv).2
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,hv,rfl⟩
  rintro _ ⟨⟨v,hv,rfl⟩,ht⟩
  exact ⟨v,(T.zero_iff hv).mp ht,rfl⟩

theorem band (k j : ℤ) : Supported (quotient T k) (portion T k j) := by
  have hh (l : ℕ) : Supported (quotient T k) (portion T k (k+l)) := by
    induction l with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      have eq : portion T k k = ⊥ := by
        apply bot_unique
        rintro _ ⟨v,hv,rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr hv
      rw [eq]
      exact nothing _
    | succ l ih =>
      apply extend T F h (by omega)
      rwa [show k+(l+1:ℕ)-1=k+(l:ℤ) by omega]
  exact (hh (j-k).toNat).sub (stable T k j) (Submodule.map_mono (T.mono (by omega)))

end gBand

/-!
## Tangential subquotients of bounded bands
-/

section gSlice

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

def slice {q : ℕ} (G : Weyl K q M) {U L : Submodule K M} (hu : G.Stable U) (hl : G.Stable L) :=
  (G.quotient L hl).submodule (U.map L.mkQ) (image (G.act_quotient _ _) hu)

variable {U L : Submodule K M} (hu : P.tail.Stable U) (hl : P.tail.Stable L)
  [CharZero K] (F : Data T) (h : Regular T.gr)
include F h

theorem part {j k : ℤ} (hj : U ≤ T.V j) (hk : T.V k ≤ L) : Regular (slice P.tail hu hl) := by
  have he : T.V k ≤ L.mkQ.ker := by rwa [Submodule.ker_mkQ]
  let f := (T.V k).liftQ L.mkQ he
  let Q := P.tail.quotient L hl
  have hf : AlgebraicBundlePush.Linear (quotient T k) Q f := by
    intro i y
    obtain ⟨v,rfl⟩ := (T.V k).mkQ_surjective y
    rw [quotient,Weyl.act_quotient]
    exact P.tail.act_quotient _ _ _ _
  have hh : U.map L.mkQ ≤ (portion T k j).map f := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hj hv,rfl⟩,rfl⟩
  exact (((band T F h k j).map hf).sub (image (P.tail.act_quotient _ _) hu) hh).choose_spec

end gSlice

end
end SharpPeriods.SpecializationGrades
