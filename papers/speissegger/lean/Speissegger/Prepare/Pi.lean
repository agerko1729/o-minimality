module

public import Speissegger.Prepare.Factor

@[expose] public section

/-! # Simultaneous analytic features and fibre analyticity -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Generic α}

theorem Bounded.pi {f : Line α → ι → ℝ} {p : ι → ℝ}
    (h : ∀ i, Bounded U (fun z => f z i) (p i)) : Bounded U f p := by
  classical
  let A := fun i => (h i).some
  let I := Σ i, (A i).I
  let x : Line α → I → ℝ := fun z j => (A j.1).x z j.2
  let q : I → ℝ := fun j => (A j.1).p j.2
  let read : (I → ℝ) → ι → ℝ := fun w i => (A i).read (fun j => w ⟨i,j⟩)
  have hx : ∀ j, RealExpr U (fun z => x z j) := fun j => (A j.1).controlled j.2
  have ht : Tendsto x U.base (𝓝 q) := tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (A j.1).limit j.2
  have hr : AnalyticAt ℝ read q := by
    refine AnalyticAt.pi fun i => ?_
    have hj : AnalyticAt ℝ (fun w : I → ℝ => fun j : (A i).I => w ⟨i,j⟩) q :=
      AnalyticAt.pi fun j => (ContinuousLinearMap.proj (⟨i,j⟩ : I) :
        (I → ℝ) →L[ℝ] ℝ).analyticAt q
    exact (A i).analytic.comp_of_eq hj rfl
  have he := eventually_all.mpr fun i => (A i).equal
  exact ⟨⟨I,x,q,hx,ht,read,hr,funext fun i => (A i).at_point,he.mono fun _ h => funext h⟩⟩

theorem Bounded.component {f : Line α → ι → ℝ} {p : ι → ℝ}
    (h : Bounded U f p) (i : ι) : Bounded U (fun z => f z i) (p i) :=
  h.comp ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _)

theorem Bounded.analytic [CompleteSpace E] {f : Line α → E} {l : E}
    (h : Bounded U f l) : ∀ᶠ z in U.base, AnalyticAt ℝ (fun x => f (z.1,x)) z.2 := by
  obtain ⟨A⟩ := h
  filter_upwards [eventually_all.mpr fun i => (A.controlled i).analytic,
    A.limit.eventually A.analytic.eventually_analyticAt, U.near A.equal] with z hx hr he
  have hb : AnalyticAt ℝ (fun x => A.x (z.1,x)) z.2 := AnalyticAt.pi hx
  exact (hr.comp_of_eq hb rfl).congr (he.mono fun _ h => h.symm)

theorem Factor.analytic {f : RealAt α} (h : Factor U f) :
    ∀ᶠ z in U.base, AnalyticAt ℝ (fun x => f (z.1,x)) z.2 := by
  obtain ⟨q,v,l,hq,hv,_,he⟩ := h
  filter_upwards [hq.analytic,hv.analytic,U.near he] with z h k e
  exact (h.mul k).congr (e.mono fun _ h => h.symm)

theorem Factor.hasDeriv {f : RealAt α} (h : Factor U f) :
    ∀ᶠ z in U.base, HasDerivAt (fun x => f (z.1,x)) (dx f z) z.2 :=
  h.analytic.mono fun _ h => h.differentiableAt.hasDerivAt

end Speissegger.Prepare
