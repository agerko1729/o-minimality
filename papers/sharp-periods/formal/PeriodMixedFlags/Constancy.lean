module

public import PeriodMixedFlags.Growth
public import PeriodMixedFlags.Semicontinuity

@[expose] public section

/-!
# Opposedness forces Zariski local constancy of every joint rank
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

variable {W G a} (T : (betti W G a).Polarization n)
  (hw : ∀ i : Fin l,W i.castSucc ≤ W i.succ) (hg : Antitone G) (D : Image P)
  (s : ∀ i,HodgeFlags.Step D (W i)) (t : ∀ p,HodgeFlags.Step D (G p))
include T hw hg s t

theorem constancy (i : Fin (l+1)) : ∀ p,Constant (W i ⊓ G p) := by
  induction i using Fin.induction with
  | zero =>
    intro p x
    have e (y : Schemes.Point S) : rank (W 0 ⊓ G p) y = 0 := by
      have h : W 0 y = ⊥ := T.first y
      change Module.finrank ℂ ↥(W 0 y ⊓ G p y) = 0
      rw [h,bot_inf_eq,finrank_bot]
    exact Filter.Eventually.of_forall fun y => (e y).trans (e x).symm
  | succ i ih =>
    intro p x
    let q := a i + ((n i + 1 - level (n i) (a i) p : ℕ) : ℤ)
    have eq : level (n i) (a i) p + level (n i) (a i) q = n i+1 := by
      unfold q level; omega
    filter_upwards [upper D _ _ (s i.succ) (t p) x,upper D _ _ (s i.succ) (t q) x,
      ih p x,ih q x,locally_constant D _ (s i.castSucc) x,
      locally_constant D _ (s i.succ) x] with y b c d e f g
    have h := balance T hw hg x i p q eq
    have k := balance T hw hg y i p q eq
    omega

end SharpPeriods.MixedFlags
