module

public import PeriodAdmissibleBetti.Covariance

@[expose] public section

/-!
# Nonzero winding tests the generator and zero winding always works
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)

variable {P s} {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ}
open AdmissibleOperator (monodromy)
open AdmissibleWeights (Chain Passes candidate)
open RelativeMonodromy (Relative)
variable {γ : Path s s}

open Monodromy (Lifted Bound)
variable {t : Schemes.Point S} {δ : Path t t}
  {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (f : C(X,Schemes.Point S))
  (d : C(X,X)) (hd : ∀ x,f (d x)=f x) {u v : X} (hg : Lifted f u (d u) γ)

include hd hg

omit [SimplyConnectedSpace X] in
theorem iterate (P : Pair S) (m : ℕ) : ∃ a : Path s s,Lifted f u (d^[m] u) a ∧
    TQ P a=TQ P γ ^ m := by
  induction m with
  | zero =>
    refine ⟨.refl s,⟨.refl u,fun _ => hg.source⟩,?_⟩
    unfold TQ
    rw [constant,pow_zero]
    rfl
  | succ m ih =>
    obtain ⟨a,ha,he⟩ := ih
    rw [iterate_succ_apply]
    refine ⟨a.trans γ,ha.trans (hg.shifts d hd m),?_⟩
    rw [pow_succ',← he]
    exact congrArg LinearEquiv.toLinearMap (concatenate P a γ)

variable (w : Weights W c) (h : Bound P γ) {m : ℕ}
include w h

theorem wound (u : Lifted f v (d^[m] v) δ) : C2 δ W c ↔ m=0 ∨ C2 γ W c := by
  obtain ⟨a,ha,he⟩ := iterate f d hd hg P m
  have hb := Monodromy.wound P f d hd hg h ha
  obtain ⟨b,e⟩ := Monodromy.square f d hd ha u
  rw [← (across w hb b e).1]
  by_cases z : m=0
  · have := stationary w hb (by rw [he,z,pow_zero,one_pow])
    exact iff_of_true this (.inl z)
  rw [repeated h z he,or_iff_right z]

theorem winding {z : X} (p : Lifted f v z δ) (j : z=d^[m] v ∨ v=d^[m] z) :
    C2 δ W c ↔ m=0 ∨ C2 γ W c := by
  rcases j with u | u
  · exact wound f d hd hg w h (u ▸ p)
  have q := Monodromy.winding P f d hd hg h p ⟨m,.inr u⟩
  rw [← reverse q]
  exact wound f d hd hg w h (u ▸ p.symm)


end SharpPeriods.AdmissibleBetti
