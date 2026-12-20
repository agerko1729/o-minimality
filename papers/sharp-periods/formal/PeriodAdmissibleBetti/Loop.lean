module

public import PeriodAdmissibleBetti.Comparison

@[expose] public section

/-!
# The boundary monodromy condition on the rational derived image
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)

open AdmissibleOperator (monodromy)
open AdmissibleWeights (Chain Passes candidate)
open RelativeMonodromy (Relative)
variable {s} (γ : Path s s)

abbrev e (x : Schemes.Point S) := exponent (rank P x)
abbrev TC := (forms P γ).toLinearMap
abbrev TQ := (moveQ P γ).toLinearMap

/-- The normalized logarithm acting on cohomology, per turn. -/
def NC := monodromy (rank P s) (exponent (rank P s)) (TC P γ)
def NQ := monodromy (rank P s) (exponent (rank P s)) (TQ P γ)

theorem compare (v : Q P s) : NC P γ (scalar P s v) = scalar P s (NQ P γ v) :=
  AdmissibleOperator.maps (scalar P s).toAddMonoidHom (fun x => (Monodromy.move_value P γ x).symm) _ _ _

variable {P} {l : ℕ} (W : Filtration P l) (c : Fin l → ℤ)

/-- Existence is imposed on the original rational stalk. -/
def C2 := ∃ M,Relative (NQ P γ) (rational W s) c M

/-- The only inputs to this test are the original transport and weights. -/
def Test := Passes (TQ P γ ^ e P s - 1) (rational W s) c (rank P s)

def MQ := candidate (TQ P γ ^ e P s - 1) (rational W s) c
def MC := candidate (TC P γ ^ e P s - 1) (W s) c

structure Result : Prop where
  q : AdmissibleOperator.Result (TQ P γ) (rational W s) c (rank P s) (exponent (rank P s))
  complex : AdmissibleOperator.Result (TC P γ) (W s) c (rank P s) (exponent (rank P s))
  test : C2 γ W c ↔ Test γ W c
  passes : Test γ W c ↔ Passes (TC P γ ^ exponent (rank P s)-1) (W s) c (rank P s)
  solution : ∀ H,Relative (NC P γ) (W s) c H ↔ C2 γ W c ∧ H=MC γ W c
  rational : ∀ H,Relative (NQ P γ) (AdmissibleBetti.rational W s) c H ↔ C2 γ W c ∧ H=MQ γ W c
  extendsQ : ∀ k,MC γ W c k=AdmissibleScalars.extend (scalar P s).toAddMonoidHom (MQ γ W c k)
  contracts : ∀ k v,scalar P s v ∈ MC γ W c k ↔ v ∈ MQ γ W c k


end SharpPeriods.AdmissibleBetti
