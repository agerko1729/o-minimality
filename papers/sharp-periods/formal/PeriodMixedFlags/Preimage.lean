module

public import PeriodMixedFlags.Affine
public import PeriodMixedFlags.Constancy

@[expose] public section

/-!
# Algebraization of the filtration induced on each weight quotient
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

theorem joint_step (i : Fin (l+1)) (p : ℤ) : HodgeFlags.Step D (W i ⊓ G p) :=
  (steps D _ _ (s i) (t p) (constancy T hw hg D s t i p)).2

theorem quotient_parts (i : Fin l) (p : ℤ) :
    HodgeFlags.Step D (preimage W G i p) ∧ ∀ U : Op S,sections D (preimage W G i p) U.val =
      sections D (W i.castSucc) U.val ⊔ (sections D (W i.succ) U.val ⊓ sections D (G p) U.val) := by
  have v := joint_step T hw hg D s t i.succ p
  have k : Constant (W i.castSucc ⊓ (W i.succ ⊓ G p)) := by
    rw [← inf_assoc,inf_eq_left.mpr (hw i)]
    exact constancy T hw hg D s t _ _
  have e := (steps D _ _ (s i.castSucc) v k).1
  refine ⟨e,fun U => ?_⟩
  rw [← meet]
  exact affine D _ _ ((step_iff _ _).mp (s i.castSucc)).1 ((step_iff _ _).mp v).1
    (locally_constant D _ e) U

end SharpPeriods.MixedFlags
