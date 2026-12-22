module

public import Speissegger.Intrinsic.Radial
public import Speissegger.Correspondence.Pole
public import Hilbert16.Interior.SceneFrame

@[expose] public section

/-! # Analyticity in the two velocity components of a chart -/

noncomputable section
open Set Filter Function Dulac
open scoped Topology
namespace Speissegger.Sphere

theorem analytic_paint (n : Space) (z : Plane) : AnalyticAt ℝ (paint n) z :=
  analytic_reflect analyticAt_const (analytic_embed analyticAt_id)

theorem paint_apply {X : Space → Space} (ht : Tangent X) {n : Space} (hn : n ∈ globe) (z : Plane) :
    (fderiv ℝ (paint n) z) (chartField n X z) = X (paint n z) := by
  let γ := Hilbert16.Interior.Scene.path z (chartField n X z)
  have hh : γ 0 = z := Hilbert16.Interior.Scene.path_zero _ _
  have h : HasDerivAt γ (chartField n X (γ 0)) 0 := by
    rw [hh]
    exact Hilbert16.Interior.Scene.path_deriv _ _
  have he := ((analytic_paint n (γ 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 h).unique
    (paint_deriv hn ht h)
  simpa only [hh] using he

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {B : Set A} {V : A × Space → Space}

theorem intrinsic_of_ambient (h : AnalyticOnNhd ℝ V (B ×ˢ globe)) : Intrinsic B V := by
  intro a ha p hp
  obtain ⟨n,hn,hpn⟩ := exists_visible hp
  refine ⟨n,hn,hpn,?_⟩
  have hj : AnalyticAt ℝ (fun z : A × Plane => (z.1,paint n z.2)) (a,read n p) :=
    analyticAt_fst.prod ((analytic_paint n _).comp_of_eq analyticAt_snd rfl)
  exact (h (a,p) ⟨ha,hp⟩).comp_of_eq hj (by rw [paint_read hn hpn])

theorem intrinsic_of_velocity
    (ht : ∀ a ∈ B, ∀ᶠ b in 𝓝 a, Tangent (fun p => V (b,p)))
    (h : ∀ a ∈ B, ∀ p ∈ globe, ∃ n ∈ globe, p ∈ visible n ∧
      AnalyticAt ℝ (fun w : A × Plane => chartField n (fun t => V (w.1,t)) w.2) (a,read n p)) :
    Intrinsic B V := by
  intro a ha p hp
  obtain ⟨n,hn,hpn,hF⟩ := h a ha p hp
  refine ⟨n,hn,hpn,?_⟩
  have hD : AnalyticAt ℝ (fun w : A × Plane => fderiv ℝ (paint n) w.2) (a,read n p) :=
    ((analytic_paint n _).fderiv).comp_of_eq analyticAt_snd rfl
  have hA : AnalyticAt ℝ (fun w : A × Plane =>
      fderiv ℝ (paint n) w.2 (chartField n (fun t => V (w.1,t)) w.2)) (a,read n p) :=
    ((ContinuousLinearMap.id ℝ (Plane →L[ℝ] Space)).analyticAt_bilinear _).comp₂ hD hF
  refine hA.congr ?_
  filter_upwards [(continuous_fst.tendsto (a,read n p)).eventually (ht a ha)] with x hx
  exact paint_apply hx hn x.2

/-- Intrinsic analyticity for a single tangent field. Only local
analyticity of its two velocity components is tested. -/
def AnalyticField (X : Space → Space) : Prop :=
  Tangent X ∧ ∀ p ∈ globe, ∃ n ∈ globe, p ∈ visible n ∧
    AnalyticAt ℝ (chartField n X) (read n p)

theorem AnalyticField.intrinsic {X : Space → Space} (h : AnalyticField X) (B : Set A) :
    Intrinsic B (fun x => X x.2) := by
  refine intrinsic_of_velocity (fun _ _ => .of_forall fun _ => h.1) ?_
  intro a _ p hp
  obtain ⟨n,hn,hpn,ha⟩ := h.2 p hp
  exact ⟨n,hn,hpn,ha.comp_of_eq analyticAt_snd rfl⟩

end Speissegger.Sphere
