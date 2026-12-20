module

public import PeriodAlgebraicBundleLog.Factor

@[expose] public section

/-! # Residues and the relative cohomology of coordinate fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine
def Claims : Prop :=
  (∀ (K R S I : Type) [Field K] [CharZero K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
      [Finite I] (X : Sheet K R (Option I)) (Y : Sheet K S (Option I)) (a : K) (P : Puncture X Y a),
      Bijective P.gysin ∧ ∀ v, P.Matches v (P.gysin v)) ∧
  (∀ (K I : Type) [Field K] [IsAlgClosed K] [Fintype I] (Q : Factor.Property K I),
    Factor.Transport Q → Factor.Fill Q → ∀ (R : Type) [CommRing R] [Algebra K R] (X : Sheet K R (Option I))
      (p : Polynomial K), p ≠ 0 → Q (X.away (Forms.poly X.frame p)) → Q X)

theorem verified : Claims := by
  constructor
  · intros K R S I _ _ _ _ _ _ _ X Y a P
    exact ⟨P.bijective,P.match_gysin⟩
  intros K I _ _ _ Q hi hf R _ _ X p hp h
  exact Factor.polynomial Q hi hf X p hp h

end SharpPeriods.AlgebraicBundleLog
