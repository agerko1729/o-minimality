module

public import PeriodWeylLocalization.Polynomial

@[expose] public section

/-!
# Elimination of a graph coordinate followed by integration
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}

namespace Quotient

variable (T : Weyl K (n+2) M)

abbrev first := (T.x 0).range
def cut := T.tail.quotient (first T) (T.tail.invariant_range _ (SpecializationPush.invariant T))
abbrev second := ((cut T).d 0).range

abbrev Out := (M ⧸ first T) ⧸ second T

def output : Weyl K n (Out T) := (cut T).cokernel

def π : M →ₗ[K] Out T := (second T).mkQ.comp (first T).mkQ

theorem surj : Surjective (π T) := (second T).mkQ_surjective.comp (first T).mkQ_surjective

theorem criterion (h : Criterion T) : Criterion (output T) :=
  SpecializationPush.cokernel _ (SpecializationPush.restrict_coker T h (SpecializationPush.invariant T))

theorem commute (i : Symbol (n+1)) (v : M) :
    (cut T).action i ((first T).mkQ v) = (first T).mkQ (T.tail.action i v) :=
  T.tail.act_quotient _ _ _ _

theorem horizontal : AlgebraicBundlePush.Linear T.tail.tail (output T) (π T) := by
  intro i v
  have he := (cut T).tail.act_quotient (second T)
    ((cut T).tail.invariant_range _ (cut T).invariant) i ((first T).mkQ v)
  cases i with
  | inl j => exact he.trans (congrArg (second T).mkQ (commute T (.inl j.succ) v))
  | inr j => exact he.trans (congrArg (second T).mkQ (commute T (.inr j.succ) v))

theorem z (v : M) : π T (T.x 0 v) = 0 := by
  have h : T.x 0 v ∈ (first T).mkQ.ker := by rw [Submodule.ker_mkQ]; exact ⟨v,rfl⟩
  exact (congrArg (second T).mkQ h).trans (map_zero _)

theorem dy (v : M) : π T (T.tail.d 0 v) = 0 := by
  change (first T).mkQ (T.tail.d 0 v) ∈ (second T).mkQ.ker
  rw [Submodule.ker_mkQ]
  exact ⟨_,commute T (.inr 0) v⟩

variable {N : Type} [AddCommGroup N] [Module K N] (q : M →ₗ[K] N)

theorem factor (hz : ∀ v, q (T.x 0 v) = 0) (hy : ∀ v, q (T.tail.d 0 v) = 0) :
    ∃ b : Out T →ₗ[K] N, ∀ v, b (π T v) = q v := by
  let a := (first T).liftQ q (by rintro _ ⟨v,rfl⟩; exact hz v)
  have he : second T ≤ a.ker := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := (first T).mkQ_surjective w
    change a ((cut T).action (.inr 0) ((first T).mkQ v)) = 0
    rw [commute]
    exact hy v
  exact ⟨(second T).liftQ a he,fun _ => rfl⟩

end Quotient

end SharpPeriods.WeylLocalization
