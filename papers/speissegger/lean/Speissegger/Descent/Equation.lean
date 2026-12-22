module

public import Speissegger.Descent.Depress
public import Speissegger.Descent.Polynomial
public import Speissegger.Terminal.Change
public import Speissegger.Prepare.Kernel
public import Speissegger.Prepare.Derivative
public import Speissegger.Prepare.Powers

/-!
# Regular state equations and the gain in a logarithmic clock

The induction distinguishes bounded logarithmic gains from unrestricted
gains. This is needed only when a change of scale preserves the order.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior Hilbert16.Interior.Scene
open Speissegger.Prepare Speissegger.Terminal
namespace Speissegger.Descent

variable {S : Scalar.System} {U : Generic S.Index} {k : ℕ}


lemma small_or_inverse {α : Type} {U : Generic α} {f : RealAt α} (h : Factor U f) :
    Bounded U f 0 ∨ (∀ᶠ t in U.base, f t ≠ 0) ∧ ∃ c, Bounded U (fun t => (f t)⁻¹) c := by
  rcases h.either with hz | hn
  · exact .inl ((Bounded.const U 0).congr hz.symm)
  by_cases hb : ∀ᶠ t in U.line, |f t| ≤ 1
  · obtain ⟨c,hc⟩ := h.of_bounded hb
    by_cases he : c = 0
    · exact .inl (he ▸ hc)
    exact .inr ⟨hn, _, hc.comp (analyticAt_id.inv he)⟩
  refine .inr ⟨hn, h.inv.of_bounded (r := 1) ?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr hb] with t ht
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ (le_of_not_ge ht)

def Controlled {α : Type} (U : Generic α) (old : α → ℝ) (G : RealAt α) : Prop :=
  ∃ l, Bounded U (fun t => (t.2 - old t.1) * G t) l

structure Equation (S : Scalar.System) (U : Generic S.Index) where
  D : Terminal.State U
  y : ℝ
  A : Kernel U y
  G : RealAt S.Index
  gain : Factor U G
  old : S.Index → ℝ
  limit : Tendsto D.z U.tested (𝓝 y)
  identity : ∀ᶠ x in U.tested,
    speed D.z x (S.V x.1 x.2) = G (project x) * A.eval D.z x * (S.V x.1 x.2).1

variable (T : Equation S U)

abbrev Equation.HasOrder (k : ℕ) := Order T.A.F T.A.p T.y k

def Equation.simple := T.A.value ≠ 0 ∨ Root.slope T.A.F (T.A.p,T.y) ≠ 0

def Simple (S : Scalar.System) (U : Generic S.Index) := ∃ T : Equation S U, T.simple

lemma Equation.low (ho : T.HasOrder k) (hk : k < 2) : Simple S U := by
  have hi := ho.active
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
  · rw [jet_zero] at hi
    exact ⟨T,.inl hi⟩
  rw [jet_one] at hi
  exact ⟨T,.inr hi⟩

lemma Equation.stationary (hz : T.G =ᶠ[U.base] 0) : Simple S U := by
  let A := Kernel.base (Bounded.const U (1:ℝ)) T.y
  have h : ∀ᶠ x in U.tested, speed T.D.z x (S.V x.1 x.2) =
      T.G (project x) * A.eval T.D.z x * (S.V x.1 x.2).1 := by
    filter_upwards [T.identity, U.from_base.eventually hz] with x hx he
    simp [hx,he]
  exact ⟨⟨T.D,T.y,A,T.G,T.gain,T.old,T.limit,h⟩,.inl one_ne_zero⟩

structure Reduced (T : Equation S U) (k : ℕ) where
  D : Terminal.State U
  limit : Tendsto D.z U.tested (𝓝 0)
  c : Line S.Index → Fin k → ℝ
  small : Bounded U c 0
  penultimate : ∀ i, i.val+1 = k → ∀ᶠ t in U.base, c t i = 0
  A : Kernel U 0
  unit : A.value ≠ 0
  nz : ∀ᶠ t in U.base, T.G t ≠ 0
  identity : ∀ᶠ x in U.tested, speed D.z x (S.V x.1 x.2) =
    T.G (project x) * ((∑ i, c (project x) i * D.z x ^ i.val) + D.z x ^ k * A.eval D.z x) *
      (S.V x.1 x.2).1

end Speissegger.Descent
