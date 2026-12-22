module

public import Speissegger.Descent.Recenter
public import Speissegger.Descent.Rescale
public import Speissegger.Prepare.Leading

/-!
# Descent for a regular analytic state equation

The induction is on the order in the state variable. At each order we
first settle all clocks with bounded logarithmic gain. An unrestricted
clock can pass to that case without decreasing the order.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior Hilbert16.Interior.Scene
open Speissegger.Prepare Speissegger.Terminal
namespace Speissegger.Descent

variable {S : Scalar.System} {U : Generic S.Index} {k : ℕ}


def Outcome (S : Scalar.System) (U : Generic S.Index) : Prop :=
  Simple S U ∨ ∃ (D : Terminal.State U) (G : RealAt S.Index) (A : Mixed U D.z) (j : ℤ),
    Factor U G ∧ A.value ≠ 0 ∧ j ≠ 0 ∧
      ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) =
        G (project x) * D.z x ^ j * A.eval x * (S.V x.1 x.2).1

lemma Reduced.leading {T : Equation S U} (H : Reduced T k) (hk : 2 ≤ k)
    (hs : ∀ i, Tendsto (fun x => H.c (project x) i / H.D.z x ^ (k-i.val)) U.tested (𝓝 0)) :
    Outcome S U := by
  let A := Mixed.leading H.A H.small H.limit hs
  have hu : A.value ≠ 0 := by rw [Mixed.leading_value]; exact H.unit
  have hv := Mixed.leading_eval H.A H.small H.limit hs H.D.nonzero
  refine .inr ⟨H.D,T.G,A,(k-1:ℕ),T.gain,hu,by omega,?_⟩
  filter_upwards [H.D.log_deriv,H.identity,hv,H.D.nonzero] with x hd he hi hn
  rw [hd.2,he,hi,zpow_natCast,power_last _ (show 1 ≤ k by omega)]
  unfold A
  field_simp

lemma Equation.advance (T : Equation S U) (ho : T.HasOrder k)
    (ih : ∀ j < k, ∀ W : Equation S U, W.HasOrder j → Outcome S U)
    (hc : ¬Controlled U T.old T.G → ∀ W : Equation S U,
      W.HasOrder k → Controlled U W.old W.G → Outcome S U) : Outcome S U := by
  by_cases hk : 2 ≤ k
  · rcases T.recenter ho hk with h | hh
    · exact .inl h
    let H := hh.some
    rcases Prepare.Scale.compare H.small H.D.track with h | hL
    · exact H.leading hk h
    rcases H.rescale hk hL.some with h | ⟨W,j,hj,hd | ⟨rfl,hn,hw⟩⟩
    · exact .inl h
    · exact ih j hd W hj
    exact hc hn W hj hw
  exact .inl (T.low ho (by omega))

theorem resolve_order (k : ℕ) : ∀ T : Equation S U, T.HasOrder k → Outcome S U := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hc (T : Equation S U) (ho : T.HasOrder k) (h : Controlled U T.old T.G) :
        Outcome S U := T.advance ho ih fun hn => (hn h).elim
    exact fun T ho => T.advance ho ih fun _ => hc

theorem Equation.resolve (T : Equation S U) (ha : T.A.active) : Outcome S U := by
  obtain ⟨k,hk⟩ := exists_order T.A.analytic ha
  exact resolve_order k T hk

end Speissegger.Descent
