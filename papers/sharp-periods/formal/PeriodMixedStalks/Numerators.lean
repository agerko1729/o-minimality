module

public import PeriodMixedStalks.Functions

@[expose] public section

/-!
# Clearing one denominator simultaneously in each component of a free frame
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles HodgeComparison AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} {U V : S.left.Opens}

theorem numerators {R T ι : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Fintype ι] (f : R) [IsLocalization.Away f T] (z : ι → T) :
    ∃ (n : ℕ) (a : ι → R), ∀ i, algebraMap R T (a i) = algebraMap R T f ^ n * z i := by
  choose k b hb using fun i => IsLocalization.Away.surj f (z i)
  let n := Finset.univ.sup k
  refine ⟨n,fun i => f^(n-k i) * b i,fun i => ?_⟩
  have h : k i ≤ n := Finset.le_sup (Finset.mem_univ i)
  rw [map_mul,map_pow,← hb,mul_comm (z i),← mul_assoc,← pow_add,Nat.sub_add_cancel h]

variable (a : Γ(S.left,U))
local notation "D" => S.left.basicOpen a
local notation "j" => S.left.basicOpen_le a

theorem on_frame (hU : IsAffineOpen U) (B : Frame.Basis M U) (v : Γ(M,D)) :
    ∃ (n : ℕ) (w : Γ(M,U)), Stalk.cut M j w = (Stalk.cutRing j a)^n • v := by
  have := hU.isLocalization_basicOpen a
  let b := B.frame j
  obtain ⟨n,q,hq⟩ := numerators a (fun i => b.repr v i)
  refine ⟨n,∑ i,q i • B.frame le_rfl i,?_⟩
  rw [map_sum,← b.sum_repr v,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Stalk.cut M j (B.frame le_rfl i) = b i := B.res le_rfl j i
  rw [cut_smul,he,smul_smul]
  exact congrArg (fun c : Γ(S.left,D) => c • b i) (hq i)

end SharpPeriods.MixedStalks
