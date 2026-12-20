module

public import PeriodMixedFlags.Lift

@[expose] public section

/-!
# Mixed comparison from prescribed Betti data on the entire smooth stratum
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open GeometricPeriods HodgeWeights PerversePeriods

structure Claims : Prop where
  rank : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {n : Fin l → ℕ}
    (W : Fin (l+1) → Flag P) (G : ℤ → Flag P) (a : Fin l → ℤ)
    (_T : (betti W G a).Polarization n) (D : Image P),
    (∀ i : Fin l,W i.castSucc ≤ W i.succ) → Antitone G →
      (∀ i,HodgeFlags.Step D (W i)) → (∀ p,HodgeFlags.Step D (G p)) →
      ∀ i p,Constant (W i ⊓ G p) ∧ HodgeFlags.Step D (W i ⊓ G p)
  existence : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {n : Fin l → ℕ} {d : ℤ}
    (W : Fin (l+1) → Flag P) (G : ℤ → Flag P) (a : Fin l → ℤ)
    (A : Realization P d) (T : (betti W G a).Polarization n),
    (∀ i,Rational (W i)) →
      (Conditions W G A ↔ Realizable W G a A T) ∧
      (Conditions W G A ↔ ∀ B : Realization P d,Realizable W G a B T)
  data : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : System P l k) (A : Realization P d) (h : Accepted T A),
      (filtered T A h).shift = T.a ∧ MixedComparison.data (graded T A h) = ⟨betti T.W T.G T.a,T.graded⟩
  morphisms : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : System P l k) (V : System Q l k) (A : Realization P d) (B : Realization Q d)
    (h : Accepted T A) (e : Accepted V B) (g : RelativeBetti.Coefficients.higher P ⟶ RelativeBetti.Coefficients.higher Q),
      StrictLift T V A B h e g ↔ Compatible T V g

theorem verified : Claims where
  rank _ _ _ T D hw hg s t i p := ⟨constancy T hw hg D s t i p,joint_step T hw hg D s t i p⟩
  existence _ _ _ A T r := ⟨criterion A T r,all_realizations A T r⟩
  data := @realizes
  morphisms := @comparison

end SharpPeriods.MixedFlags
