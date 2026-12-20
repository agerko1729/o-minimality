module

public import PeriodAnalyticDR.Coordinates
public import PeriodAnalyticDR.Pullback
public import PeriodPoincare.Primitive

@[expose] public section

/-!
# Local primitives in a flat bundle
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable {k : ℕ} {x : Points X} {s t : Forms F k}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

open scoped BigOperators

theorem exterior_sum {ι : Type*} (z : ι → Forms F k) (J : Finset ι)
    (h : ∀ i ∈ J, LocalForm F k x (z i)) :
    exterior (∑ i ∈ J, z i) x = ∑ i ∈ J, exterior (z i) x := by
  induction J using Finset.induction with
  | empty => simp [exterior_zero]
  | insert i J hi ih =>
    have hij : ∀ j ∈ J, LocalForm F k x (z j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hj : LocalForm F k x (∑ j ∈ J, z j) := ((omega F k).atPoint x).sum_mem hij
    rw [Finset.sum_insert hi, Finset.sum_insert hi, exterior_add (h i (Finset.mem_insert_self _ _)) hj,
      ih hij]

/-- Pull back to a coordinate ball, solve the scalar equations
and reassemble the primitives in a horizontal frame. -/
theorem LocalForm.primitive {s : Forms F (k+1)} (hs : LocalForm F (k+1) x s)
    (he : ∀ᶠ y in 𝓝 x, exterior s y = 0) :
    ∃ t : Forms F k, LocalForm F k x t ∧ ∀ᶠ y in 𝓝 x, exterior t y = s y := by
  obtain ⟨B, hB⟩ := Patch.exists_near F x
  have hx := hB.self_of_nhds
  have h (i : Fin B.D.r) : ∃ u : Vec B.n → Form B.n k, AnalyticAt ℂ u (B.u x) ∧
      extDeriv u =ᶠ[𝓝 (B.u x)] pull (B.probe hx i) s :=
    Poincare.primitive (hs.analytic (B.probe hx i)) (pull_closed (B.probe hx i) he)
  choose u hu eu using h
  let A := fun i => B.lift i (u i)
  have hav (i) : ∀ᶠ y in 𝓝 x, (A i).valid y := by
    filter_upwards [hB, hx.continuous.eventually (hu i).eventually_analyticAt] with y hy v
    exact B.valid hy i v
  have ha (i) : LocalForm F k x (A i).eval := .term _ (hav i)
  refine ⟨∑ i, (A i).eval, ((omega F k).atPoint x).sum_mem (fun i _ => ha i), ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hB, hs.near, eventually_all.mpr hav,
    eventually_all.mpr (fun i => (ha i).near),
    eventually_all.mpr (fun i => hx.continuous.eventually (eu i))] with y hY hy hv h' e
  have h0 : ∀ᶠ z in 𝓝 y, B.Good z := hY
  rw [exterior_sum _ _ (fun i _ => h' i)]
  funext a
  ext v
  rw [B.reconstruct h0 a hy v, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(A i).exterior_eval (hv i)]
  change B.dual i y (a.g y) * extDeriv (u i) (B.u y)
    (fun j => fderiv ℂ (B.u ∘ a.p) a.z (v j)) = _
  rw [e i, B.pull_eq hx h0.self_of_nhds]

end SharpPeriods.AnalyticDR
