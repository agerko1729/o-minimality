module

public import Speissegger.ItineraryBounds
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Arbitrarily small balls give suitable blocks

Only regularity of the two reference endpoints is used. Every sufficiently
small ball containing an actual endpoint lies in a region where one
coordinate of the velocity is nonzero. For all other balls one can extend
the visit to the frontier.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin

namespace Speissegger.Itinerary

set_option autoImplicit false

variable {A : Type} {L : Set Atom}

def ballBlock (r : ℝ) (c : Plane) : Block A :=
  let U := {z : A × Plane | z.2 ∈ Metric.ball c r}
  ⟨U,U,U,U⟩

def ballWord (r : ℝ) (cs : List Plane) : List (Block A) := cs.map (ballBlock r)

theorem plane_ball (c : Plane) (r : ℝ) : Definable L (Metric.ball c r) := by
  let p := (DefMap.var (T := L) (X := Plane)).sub (DefMap.const c)
  have h : Definable L (Ioo (-r) r) :=
    ((DefMap.const (-r)).less DefMap.var).inter (DefMap.var.less (DefMap.const r))
  have he : Metric.ball c r = {w | (w-c).1 ∈ Ioo (-r) r ∧ (w-c).2 ∈ Ioo (-r) r} := by
    ext w
    simp only [Metric.mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,
      abs_lt,mem_ofPred_eq,mem_Ioo]
  rw [he]
  exact (p.fst.test h).inter (p.snd.test h)

theorem plane_boundary (c : Plane) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (frontier (Metric.ball c r)) := by
  rw [frontier_ball c hr.ne']
  apply isPreconnected_sphere
  simp [Plane]
  norm_num

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {a : A} {x y : Plane}

theorem ballBlock_named (r : ℝ) (c : Plane) : (ballBlock (A := A) r c).Named L := by
  have h := (DefMap.var (T := L) (X := A × Plane)).snd.test (plane_ball c r)
  exact ⟨h,h,h,h⟩

theorem named_neighborhood {U : Set A} (hU : U ∈ 𝓝 a) :
    ∃ E ∈ 𝓝 a, Definable L E ∧ E ⊆ U := by
  have hn : a ∉ closure Uᶜ := by
    rw [closure_compl]
    exact fun he => he (mem_interior_iff_mem_nhds.mpr hU)
  rw [mem_closure_quad] at hn
  push Not at hn
  obtain ⟨r,hr,hu⟩ := hn
  let E := {y | Domain.quad (a-y) < r*r}
  have hE : Definable L E := ((DefMap.const a).sub DefMap.var).quad.less (DefMap.const (r*r))
  have he : E ∈ 𝓝 a := by
    apply mem_interior_iff_mem_nhds.mp
    by_contra hn
    have hz : a ∈ closure Eᶜ := by rwa [closure_compl]
    obtain ⟨y,hy,hd⟩ := mem_closure_quad.mp hz r hr
    exact hy hd
  exact ⟨E,he,hE,fun y hy => by_contra (fun hn => (hu y hn).not_gt hy)⟩

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem endpoint_chart (hv : ContinuousAt V (a,x)) (hx : V (a,x) ≠ 0) :
    ∃ (i : Bool) (r : ℝ), 0 < r ∧ ∀ a' z, dist a' a < r → dist z x < r →
      Geometry.axis i (V (a',z)) ≠ 0 := by
  have hi : ∃ i : Bool, Geometry.axis i (V (a,x)) ≠ 0 := by
    by_cases h : (V (a,x)).1 = 0
    · exact ⟨false,fun k => hx (Prod.ext h k)⟩
    exact ⟨true,h⟩
  obtain ⟨i,hi⟩ := hi
  have h := ((Geometry.axis i).continuous.continuousAt.comp hv).eventually_ne hi
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨i,r,hr,fun a' z ha hz => hr' ?_⟩
  simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using And.intro ha hz

/-- The radius is uniform for every centre in the entire plane. -/
theorem endpoint_neighborhood (hxv : ContinuousAt V (a,x)) (hyv : ContinuousAt V (a,y))
    (hx : V (a,x) ≠ 0) (hy : V (a,y) ≠ 0) :
    ∃ E ∈ 𝓝 (a,x,y), Definable L E ∧ ∃ ρ > (0:ℝ),
      ∀ r, 0 < r → r ≤ ρ → ∀ c, Suitable V E (ballBlock r c) := by
  obtain ⟨i,r₀,hr₀,h₀⟩ := endpoint_chart hxv hx
  obtain ⟨j,r₁,hr₁,h₁⟩ := endpoint_chart hyv hy
  let ρ := min r₀ r₁ / 4
  have hρ : 0 < ρ := div_pos (lt_min hr₀ hr₁) (by norm_num)
  have hρ₀ : 4*ρ ≤ r₀ := by dsimp [ρ]; linarith [min_le_left r₀ r₁]
  have hρ₁ : 4*ρ ≤ r₁ := by dsimp [ρ]; linarith [min_le_right r₀ r₁]
  obtain ⟨E,he,hE,hsub⟩ := named_neighborhood (L := L) (Metric.ball_mem_nhds (a,x,y) hρ)
  refine ⟨E,he,hE,ρ,hρ,fun r hr hr' c a' x' y' he' => ?_⟩
  have hd := hsub he'
  change max (dist a' a) (max (dist x' x) (dist y' y)) < ρ at hd
  simp only [max_lt_iff] at hd
  have bound (z u v : Plane) (hz : (a',z) ∈ (ballBlock r c).inlet ∪
      (ballBlock r c).inside ∪ (ballBlock r c).outlet)
      (hu : u ∈ Metric.ball c r) (hv : dist u v < ρ) : dist z v < 3*ρ := by
    have hzc : dist z c < r := by rcases hz with (h | h) | h <;> exact h
    have hcu : dist c u < r := by rw [dist_comm]; exact hu
    linarith [dist_triangle z c u,dist_triangle z u v]
  by_cases hxin : x' ∈ Metric.ball c r
  · exact .inl ⟨i,fun z hz => h₀ _ _ (by linarith [hd.1])
      (by linarith [bound z x' x hz hxin hd.2.1])⟩
  by_cases hyin : y' ∈ Metric.ball c r
  · exact .inl ⟨j,fun z hz => h₁ _ _ (by linarith [hd.1])
      (by linarith [bound z y' y hz hyin hd.2.2])⟩
  exact .inr ⟨Metric.isOpen_ball,plane_boundary c hr,hxin,hyin,Subset.rfl⟩

end Speissegger.Itinerary
