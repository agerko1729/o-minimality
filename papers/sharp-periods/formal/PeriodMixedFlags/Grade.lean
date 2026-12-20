module

public import PeriodMixedFlags.Dimension
public import PeriodMixedFlags.Rank

@[expose] public section

/-!
# The pure filtration induced by two Betti flags at any integer index
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes)
open MixedStrictness (level level_le)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {n : Fin l → ℕ}
  (W : Fin (l+1) → Flag P) (G : ℤ → Flag P) (a : Fin l → ℤ)

def preimage (i : Fin l) (p : ℤ) := W i.castSucc ⊔ (W i.succ ⊓ G p)

def betti : Flags P l where
  W x i := W i x
  G x p := G p x
  H x i j := preimage W G i (a i+j) x

variable {W G a} (T : (betti W G a).Polarization n)
  (hw : ∀ i : Fin l,W i.castSucc ≤ W i.succ) (hg : Antitone G)
  (x : Schemes.Point S) (i : Fin l) (p : ℤ)
include T hw hg

omit hw in
theorem quotient_step (v : (betti W G a).high x i) :
    v.val ∈ preimage W G i p x ↔ ((betti W G a).low x i).mkQ v ∈
      (T.H x i).pure.tail (level (n i) (a i) p) := by
  have down : Antitone (fun p => preimage W G i p x) :=
    fun _ _ e => sup_le_sup_left (inf_le_inf_left _ (hg e x)) _
  have e (j : ℕ) (hj : j ≤ n i+1) : v.val ∈ preimage W G i (a i+j) x ↔
      ((betti W G a).low x i).mkQ v ∈ (T.H x i).pure.tail j := T.induced x i j hj v
  rcases le_total p (a i) with h | h
  · rw [show level (n i) (a i) p = 0 by unfold level; omega,MixedStrictness.tail_first]
    refine ⟨fun _ => Submodule.mem_top,fun _ => down (show p ≤ a i + (0 : ℕ) by omega) ?_⟩
    apply (e 0 (by omega)).mpr
    rw [MixedStrictness.tail_first]; exact Submodule.mem_top
  rcases le_total p (a i+n i+1) with k | k
  · rw [← e _ (level_le _ _ _),show a i + (level (n i) (a i) p : ℤ) = p by unfold level; omega]
  rw [show level (n i) (a i) p = n i+1 by unfold level; omega]
  refine ⟨fun hv => (e _ le_rfl).mp (down (by omega) hv),fun hv => ?_⟩
  rw [MixedStrictness.tail_last,Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hv
  exact (show W i.castSucc x ≤ preimage W G i p x from le_sup_left) hv

end SharpPeriods.MixedFlags
