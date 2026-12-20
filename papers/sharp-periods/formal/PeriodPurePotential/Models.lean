module

public import PeriodPurePotential.Primitive

@[expose] public section

/-! # Local holomorphic primitives and real potentials in an analytic coframe. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePotential
open AlgebraicBundleSheet
variable {J X : Type} [Fintype J] [TopologicalSpace X] (A : Domain X J)

theorem local_primitive (f : J → A.Scalar)
    (h : ∀ i j,A.partial' i (f j) = A.partial' j (f i)) (x : X) :
    ∃g : Vec J → ℂ, AnalyticAt ℂ g (A.q x) ∧
      ∀ᶠy in 𝓝 x, AnalyticAt ℂ g (A.q y) ∧ ∀i, D i g (A.q y)=(f i).val y := by
  let a := fun i => A.model (f i) x
  have b (i) := A.models (f i) x
  have c (i j : J) : D i (a j) =ᶠ[𝓝 (A.q x)] D j (a i) := by
    apply A.homeo.isOpenMap.nhds_le x
    change ∀ᶠy in 𝓝 x, D i (a j) (A.q y) = D j (a i) (A.q y)
    filter_upwards [(b i).near,(b j).near] with y hi hj
    exact (A.partial_eq hj _).symm.trans
      ((congrArg (fun k : A.Scalar => k.val y) (h i j)).trans (A.partial_eq hi _))
  obtain ⟨g,hg,e⟩ := primitive (A.q x) a (fun i => (b i).1) c
  refine ⟨g,hg,?_⟩
  filter_upwards [A.homeo.continuous.continuousAt.eventually (hg.eventually_analyticAt.and e),
    eventually_all.mpr (fun i => (b i).2)] with y h' he
  exact ⟨h'.1,fun i => (h'.2 i).trans (he i).symm⟩

def Models (u : X → ℝ) (x : X) (g : Vec J → ℂ) :=
  AnalyticAt ℂ g (A.q x) ∧ ∀ᶠy in 𝓝 x, u y-u x=(g (A.q y)).im-(g (A.q x)).im

variable {A} {u : X → ℝ} {x : X} {g : Vec J → ℂ} (h : Models A u x g)
include h

theorem Models.continuous : ContinuousAt u x := by
  have hc := Complex.continuous_im.continuousAt.comp
    (h.1.continuousAt.comp A.homeo.continuous.continuousAt)
  exact (hc.add_const (u x-(g (A.q x)).im)).congr_of_eventuallyEq (h.2.mono fun _ e => by
    dsimp only [comp_apply]
    linarith)

theorem Models.max (hm : IsLocalMax u x) :
    (∀ᶠy in 𝓝 x,u y=u x) ∧ ∀i,D i g (A.q x)=0 := by
  have m : IsLocalMax (Complex.im ∘ g) (A.q x) := by
    apply A.homeo.isOpenMap.nhds_le x
    change ∀ᶠy in 𝓝 x,(g (A.q y)).im ≤ (g (A.q x)).im
    filter_upwards [hm,h.2] with y p q
    linarith
  have b : g =ᶠ[𝓝 (A.q x)] (fun _ => g (A.q x)) := maximum h.1 m
  refine ⟨?_,fun i => by rw [D,b.fderiv_eq]; simp⟩
  filter_upwards [h.2,A.homeo.continuous.continuousAt.eventually b] with y e f
  exact sub_eq_zero.mp (e.trans (by rw [f,sub_self]))

end SharpPeriods.PurePotential
