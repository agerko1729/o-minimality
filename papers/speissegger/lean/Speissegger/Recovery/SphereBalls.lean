module

public import Speissegger.Recovery.SphereDisk
public import Speissegger.Recovery.SphereGraphs

@[expose] public section

/-!
# Admissible neighborhoods for regular spherical endpoints

Near a regular endpoint a single chart component stays nonzero.
Elsewhere a small enclosing disk avoids both endpoints. A single
ball radius and endpoint tolerance work for all centers.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {A : Type} {L : Set Atom}

def ballBlock (D : Space → Set Space) (r : ℝ) (c : Space) : Block A :=
  let U := {w | w.2 ∈ Metric.ball c r}
  ⟨U,U,U,{w | w.2 ∈ D c}⟩

def ballWord (D : Space → Set Space) (r : ℝ) (cs : List Space) : List (Block A) :=
  cs.map (ballBlock D r)

theorem space_ball (c : Space) (r : ℝ) : Definable L (Metric.ball c r) := by
  let p := DefMap.var (T := L) (X := Space)
  have he : Metric.ball c r = {w | w.1 ∈ Metric.ball c.1 r ∧ w.2-c.2 ∈ Ioo (-r) r} := by
    ext w
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt,mem_ofPred_eq,mem_Ioo]
  have h : Definable L (Ioo (-r) r) :=
    ((DefMap.const (-r)).less DefMap.var).inter (DefMap.var.less (DefMap.const r))
  rw [he]
  exact (p.fst.test (Speissegger.Itinerary.plane_ball c.1 r)).inter
    ((p.snd.sub (DefMap.const c.2)).test h)

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {a : A} {x y : Space}

theorem ballBlock_named {D : Space → Set Space} {c : Space} (h : Definable L (D c))
    (r : ℝ) : (ballBlock (A := A) D r c).Named L := by
  let p := DefMap.var (T := L) (X := A × Space)
  have hu := p.snd.test (space_ball c r)
  exact ⟨hu,hu,hu,p.snd.test h⟩

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem endpoint_chart (hv : ContinuousAt V (a,x)) (ht : Tangent (fun z => V (a,z)))
    (hg : x ∈ globe) (hx : V (a,x) ≠ 0) :
    ∃ n ∈ globe, ∃ (i : Bool) (r : ℝ), 0 < r ∧ ∀ a' z, z ∈ globe →
      dist a' a < r → dist z x < r →
      z ∈ visible n ∧ Geometry.axis i (chartField n (fun p => V (a',p)) (read n z)) ≠ 0 := by
  obtain ⟨n,hn,hxv⟩ := exists_visible hg
  let F := fun w : A × Space => velocity (read n w.2) (reflect n (V w))
  have he (m : A) (z : Space) (hz : z ∈ visible n) :
      chartField n (fun p => V (m,p)) (read n z) = F (m,z) := by
    rw [chartField,paint_read hn hz]
  have hF : ContinuousAt F (a,x) := by
    let f := fun w : Plane × Space => velocity w.1 w.2
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun _ =>
      (analytic_velocity analyticAt_fst analyticAt_snd).continuousAt
    have hd : Continuous (reflect n) := continuous_iff_continuousAt.mpr fun _ =>
      (analytic_reflect analyticAt_const analyticAt_id).continuousAt
    exact hc.continuousAt.comp (((read_continuousAt hn hxv).comp_of_eq continuousAt_snd rfl).prodMk
      (hd.continuousAt.comp hv))
  have hne : F (a,x) ≠ 0 := by
    rw [← he _ _ hxv,chart_regular ht hn,paint_read hn hxv]
    exact hx
  have hi : ∃ i : Bool, Geometry.axis i (F (a,x)) ≠ 0 := by
    by_cases h : (F (a,x)).1 = 0
    · exact ⟨false,fun k => hne (Prod.ext h k)⟩
    exact ⟨true,h⟩
  obtain ⟨i,hi⟩ := hi
  have h := ((Geometry.axis i).continuous.continuousAt.comp hF).eventually_ne hi
  have hmiss : ∀ᶠ w : A × Space in 𝓝 (a,x), w.2 ≠ pole n :=
    continuousAt_snd.eventually_ne hxv.2
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hmiss.and h)
  refine ⟨n,hn,i,r,hr,fun a' z hz ha hz' => ?_⟩
  obtain ⟨hne,hi'⟩ := hr' (show (a',z) ∈ Metric.ball (a,x) r from max_lt ha hz')
  have hv' : z ∈ visible n := ⟨hz,hne⟩
  exact ⟨hv',by rw [he _ _ hv']; exact hi'⟩

theorem endpoint_neighborhood (hxv : ContinuousAt V (a,x)) (hyv : ContinuousAt V (a,y))
    (ht : Tangent (fun z => V (a,z))) (hxg : x ∈ globe) (hyg : y ∈ globe)
    (hx : V (a,x) ≠ 0) (hy : V (a,y) ≠ 0) :
    ∃ E ∈ 𝓝 (a,x,y), Definable L E ∧ ∃ τ > (0:ℝ), ∃ D : Space → Set Space,
      ∀ r, 0 < r → r ≤ τ → ∀ c, (ballBlock (A := A) D r c).Named L ∧
        Suitable V E (ballBlock D r c) := by
  obtain ⟨n,hn,i,r₀,hr₀,h₀⟩ := endpoint_chart hxv ht hxg hx
  obtain ⟨m,hm,j,r₁,hr₁,h₁⟩ := endpoint_chart hyv ht hyg hy
  let ρ := min r₀ r₁ / 4
  have hρ : 0 < ρ := div_pos (lt_min hr₀ hr₁) (by norm_num)
  have hρ₀ : 4*ρ ≤ r₀ := by dsimp [ρ]; linarith [min_le_left r₀ r₁]
  have hρ₁ : 4*ρ ≤ r₁ := by dsimp [ρ]; linarith [min_le_right r₀ r₁]
  obtain ⟨E,he,hE,hsub⟩ := Speissegger.Itinerary.named_neighborhood (L := L) (Metric.ball_mem_nhds (a,x,y) hρ)
  obtain ⟨τ,hτ,hτρ,hbasis⟩ := uniform_basis (L := L) hρ
  choose D hD using hbasis
  refine ⟨E,he,hE,τ,hτ,D,fun r _ hr c => ⟨ballBlock_named (hD c).known _,?_⟩⟩
  intro a' x' y' he'
  have hd := hsub he'
  change max (dist a' a) (max (dist x' x) (dist y' y)) < ρ at hd
  simp only [max_lt_iff] at hd
  have bound (z u v : Space) (hz : (a',z) ∈ (ballBlock D r c).inlet ∪
      (ballBlock D r c).inside ∪ (ballBlock D r c).outlet)
      (hu : u ∈ D c) (hv : dist u v < ρ) : dist z v < 3*ρ := by
    have hzc : dist z c < r := by rcases hz with (h | h) | h <;> exact h
    have hcu : dist c u < ρ := by rw [dist_comm]; exact (hD c).outer hu
    linarith [dist_triangle z c u,dist_triangle z u v]
  by_cases hxin : x' ∈ D c
  · exact .inl ⟨n,hn,i,fun z hg hz => h₀ _ _ hg (by linarith [hd.1])
      (by linarith [bound z x' x hz hxin hd.2.1])⟩
  by_cases hyin : y' ∈ D c
  · exact .inl ⟨m,hm,j,fun z hg hz => h₁ _ _ hg (by linarith [hd.1])
      (by linarith [bound z y' y hz hyin hd.2.2])⟩
  exact .inr ⟨(hD c).openRel,(hD c).borderConn,hxin,hyin,
    fun _ hz => (hD c).inner ⟨Metric.ball_subset_ball hr hz.1,hz.2⟩⟩

end Speissegger.Sphere.Itinerary
