module

public import PeriodAdmissibleBetti.Analytic

@[expose] public section

/-!
# Boundary discs through a compactification or a locally closed immersion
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

open Filter CategoryTheory DiscMonodromy
open Monodromy (punctured left)
variable {T : Schemes.Space} (i : S ⟶ T)
  [IsImmersion i.left] (g : ℂ → Schemes.Point T) {r q : ℝ}
  {f : C(punctured r,Schemes.Point S)} {a : C(punctured q,Schemes.Point S)}

theorem restriction (p : GoodLift g i r f) (t : GoodLift g i q a) (h : q≤r) :
    a=f.comp (widen h) := by
  apply ContinuousMap.ext
  intro z
  exact (Schemes.along_inj i) ((t.1 z).trans (p.1 (widen h z)).symm)

theorem independent (w : Weights W c) (p : GoodLift g i r f) (t : GoodLift g i q a) :
    All f W c ↔ All a W c := by
  rcases le_total q r with h | h
  · rw [restriction i g p t h]
    exact (shrink f w p.2.1 h).symm
  rw [restriction i g t p h]
  exact shrink a w t.2.1 h

/-- Admissibility condition on the rational monodromy for this boundary
germ. The test is independent of the allowed radius. -/
def AtGerm (W : Filtration P l) (c : Fin l → ℤ) : Prop :=
  ∀ r f,GoodLift g i r f → All f W c

theorem atGerm (w : Weights W c) (p : GoodLift g i r f) (z : left r) :
    AtGerm i g W c ↔ Test ((turn z).map f.continuous) W c := by
  rw [← generator f w p.2.1 z]
  exact ⟨fun u => u _ _ p,fun u _ _ t => (independent i g w p t).mp u⟩

variable [LocallyOfFiniteType T.hom]

theorem boundary (w : Weights W c) (p : HodgeComparison.Curve g 0) (v : Visits g i) :
    ∀ᶠ r in atBot,∃! f, GoodLift g i r f ∧
      (∀ z : left r, AtGerm i g W c ↔ Test ((turn z).map f.continuous) W c) ∧
      ∀ (b : punctured r) (δ : Path b b),Result (δ.map f.continuous) W c := by
  filter_upwards [DiscMonodromy.boundary g i p v] with r h
  obtain ⟨f,hf,t⟩ := h
  exact ⟨f,⟨hf,atGerm i g w hf,fun _ δ => disc f w hf.2.1 δ⟩,fun _ u => t _ u.1⟩


end SharpPeriods.AdmissibleBetti
