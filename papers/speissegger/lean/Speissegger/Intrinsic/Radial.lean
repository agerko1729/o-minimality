module

public import Speissegger.Recovery.SphereStereo

@[expose] public section

/-!
# Intrinsic analyticity and a common ambient extension

Analyticity in a stereographic chart at each point is enough.
No condition on the originally given values off the sphere is
needed. Radial projection supplies a uniform extension.
-/

noncomputable section
open Set Filter Function Dulac
open scoped Topology
namespace Speissegger.Sphere

def radial (p : Space) := (Real.sqrt (dot p p))⁻¹ • p

theorem radial_eq {p : Space} (hp : p ∈ globe) : radial p = p := by
  change dot p p = 1 at hp
  simp [radial,hp]

theorem radial_mem {p : Space} (hp : 0 < dot p p) : radial p ∈ globe := by
  have hn := (Real.sqrt_pos.2 hp).ne'
  change dot (radial p) (radial p) = 1
  unfold radial
  rw [dot_smul,dot_swap ((Real.sqrt (dot p p))⁻¹ • p) p,dot_smul]
  field_simp
  exact (Real.sq_sqrt hp.le).symm

theorem analytic_sqrt {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ Real.sqrt u := by
  have h : AnalyticAt ℝ (fun t : ℝ => Real.exp (Real.log t * (1/2))) u :=
    ((analyticAt_log hu).mul analyticAt_const).rexp'
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hu] with t ht
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht]

theorem analytic_radial {p : Space} (hp : p ∈ globe) : AnalyticAt ℝ radial p := by
  have hp' : 0 < dot p p := by rw [show dot p p = 1 from hp]; exact zero_lt_one
  have hg : AnalyticAt ℝ (fun w : Space => dot w w) p := analytic_dot analyticAt_id analyticAt_id
  exact (((analytic_sqrt hp').comp_of_eq hg rfl).inv (Real.sqrt_pos.2 hp').ne').smul analyticAt_id

theorem radial_visible {n p : Space} (hp : p ∈ visible n) :
    ∀ᶠ q in 𝓝 p, radial q ∈ visible n := by
  have hp' : 0 < dot p p := by rw [show dot p p = 1 from hp.1]; exact zero_lt_one
  have hh : ContinuousAt (fun w : Space => dot w w) p :=
    (analytic_dot analyticAt_id analyticAt_id).continuousAt
  have hn : radial p ≠ pole n := (radial_eq hp.1).symm ▸ hp.2
  filter_upwards [hh.tendsto.eventually (lt_mem_nhds hp'),
    (analytic_radial hp.1).continuousAt.eventually_ne hn] with t ht hn
  exact ⟨radial_mem ht,hn⟩

theorem analytic_read {n p : Space} (hn : n ∈ globe) (hp : p ∈ visible n) :
    AnalyticAt ℝ (read n) p := by
  have h : AnalyticAt ℝ (reflect n) p := analytic_reflect analyticAt_const analyticAt_id
  have hz := nonpole (reflect_mem hn hp.1) (reflect_visible hn hp)
  have hd : AnalyticAt ℝ (fun q => 1 - (reflect n q).2) p :=
    analyticAt_const.sub (analyticAt_snd.comp h)
  exact ((analyticAt_fst.comp (analyticAt_fst.comp h)).div hd hz).prod
    ((analyticAt_snd.comp (analyticAt_fst.comp h)).div hd hz)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The three ambient velocity components are analytic jointly in
the parameters and two local coordinates on the surface. -/
def Intrinsic (B : Set A) (V : A × Space → Space) :=
  ∀ a ∈ B, ∀ p ∈ globe, ∃ n ∈ globe, p ∈ visible n ∧
    AnalyticAt ℝ (fun z : A × Plane => V (z.1,paint n z.2)) (a,read n p)

def extend (V : A × Space → Space) (x : A × Space) := V (x.1, radial x.2)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
theorem extend_eq (V : A × Space → Space) (a : A) {p : Space} (hp : p ∈ globe) :
    extend V (a,p) = V (a,p) := by simp [extend,radial_eq hp]

theorem Intrinsic.extended {B : Set A} {V : A × Space → Space} (h : Intrinsic B V) :
    AnalyticOnNhd ℝ (extend V) (B ×ˢ globe) := by
  rintro ⟨a,p⟩ ⟨ha,hp⟩
  obtain ⟨n,hn,hpn,hV⟩ := h a ha p hp
  have hb : AnalyticAt ℝ (fun q : Space => read n (radial q)) p :=
    (analytic_read hn hpn).comp_of_eq (analytic_radial hp) (radial_eq hp)
  have hc : AnalyticAt ℝ (fun t : A × Space => (t.1,read n (radial t.2))) (a,p) :=
    analyticAt_fst.prod (hb.comp_of_eq analyticAt_snd rfl)
  refine (hV.comp_of_eq hc (by simp [radial_eq hp])).congr ?_
  filter_upwards [(continuous_snd.tendsto (a,p)).eventually (radial_visible hpn)] with t ht
  exact congrArg (fun v => V (t.1,v)) (paint_read hn ht)

end Speissegger.Sphere
