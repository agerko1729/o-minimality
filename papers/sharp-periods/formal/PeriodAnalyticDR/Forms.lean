module

public import PeriodAnalyticDR.Probes
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

@[expose] public section

/-!
# Local pullback of differential forms against horizontal duals
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}


abbrev Form (n k : ℕ) := (Vec n) [⋀^Fin k]→L[ℂ] ℂ

/-- A bundle-valued alternating form, recorded by its contractions
on probe tangents. Analyticity and compatibility across charts
are imposed by local expressions. -/
abbrev Value (F : Connection M) (k : ℕ) (x : Points X) :=
  (a : TangentProbe F x) → Form a.n k

abbrev Forms (F : Connection M) (k : ℕ) := (x : Points X) → Value F k x

variable {k : ℕ} {x : Points X} (a : TangentProbe F x)

def Valid (z : Vec a.n) : Prop := Probe a.p z ∧ a.O ∈ 𝓝 (a.p z)

abbrev shift (z : Vec a.n) (h : Valid a z) : TangentProbe F (a.p z) :=
  ⟨a.n, a.p, z, rfl, h.1, a.O, h.2, a.g, a.flat⟩

def pull (s : Forms F k) (z : Vec a.n) : Form a.n k :=
  if h : Valid a z then s (a.p z) (shift a z h) else 0

theorem center (s : Forms F k) : pull a s a.z = s x a := by
  rcases a with ⟨n, p, z, rfl, hp, O, h, g, hg⟩
  exact dite_eq_left ⟨hp, h⟩

theorem pull_shift (s : Forms F k) {z} (h : Valid a z) :
    pull (shift a z h) s = pull a s := rfl

theorem pull_add (s t : Forms F k) : pull a (s+t) = pull a s + pull a t := by
  funext z
  by_cases h : Valid a z <;> simp [pull, h]

theorem pull_smul (c : ℂ) (s : Forms F k) : pull a (c • s) = c • pull a s := by
  funext z
  by_cases h : Valid a z <;> simp [pull, h]
  ext v
  exact (mul_zero c).symm

theorem pull_zero : pull (k := k) a 0 = 0 := by
  funext z
  by_cases h : Valid a z <;> simp [pull, h]

theorem approaches : Tendsto a.p (𝓝 a.z) (𝓝 x) := by
  simpa only [ContinuousAt, a.center] using a.test.continuous

theorem pull_congr {s t : Forms F k} (h : ∀ᶠ y in 𝓝 x, s y = t y) :
    pull a s =ᶠ[𝓝 a.z] pull a t := by
  filter_upwards [(approaches a).eventually h] with z hz
  unfold pull
  rw [hz]

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem valid_near : ∀ᶠ z in 𝓝 a.z, Valid a z :=
  (probe_near (M := M) a.test).and
    ((approaches a).eventually (eventually_eventually_nhds.mpr a.neighborhood))

end SharpPeriods.AnalyticDR
