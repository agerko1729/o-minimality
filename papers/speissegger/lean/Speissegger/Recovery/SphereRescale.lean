module

public import Speissegger.Recovery.SphereGraphs

@[expose] public section

/-!
# Positive scalar normalization of a spherical field

The scalar is constant on each parameter fibre. Physical travel
times change by its reciprocal. Endpoints, marks, ordered restrictions,
and the uniform depth of a chart certificate are preserved.
-/

noncomputable section
open Set Dulac Hilbert16 DulacOmin

namespace Speissegger.Sphere

set_option autoImplicit false

variable {X Y : Space → Space} {H : Set Space} {γ : ℝ → Space}
  {s t c : ℝ} {x y z n : Space}

def speeds (X Y : Space → Space) (c : ℝ) := ∀ p ∈ globe, Y p = c • X p
def faster (c : ℝ) (γ : ℝ → Space) (t : ℝ) := γ (t*c)

theorem speeds.symm (h : speeds X Y c) (hc : 0 < c) : speeds Y X c⁻¹ := by
  intro p hp
  rw [h p hp,inv_smul_smul₀ hc.ne']

theorem faster_div (hc : 0 < c) (γ : ℝ → Space) (t : ℝ) : faster c γ (t/c) = γ t := by
  rw [faster,div_mul_cancel₀ _ hc.ne']

theorem Segment.faster (h : Segment X H γ s t) (hc : 0 < c) (he : speeds X Y c) :
    Segment Y H (faster c γ) (s/c) (t/c) := by
  have hcc (u) (hu : u ∈ Icc (s/c) (t/c)) : u*c ∈ Icc s t :=
    ⟨(div_le_iff₀ hc).mp hu.1,(le_div_iff₀ hc).mp hu.2⟩
  refine ⟨div_lt_div_of_pos_right h.lt hc,?_,?_,?_,fun u hu => h.surface (hcc _ hu)⟩
  · intro u hu
    have hq := hcc u hu
    have hd := (h.deriv _ hq).scomp_of_eq u ((hasDerivAt_id' u).mul_const c) rfl
    change HasDerivAt (fun t => γ (t*c)) (Y (γ (u*c))) u
    rw [he _ (h.surface hq)]
    simpa only [Function.comp_def,one_mul] using hd
  · intro u hu
    have hq := hcc u hu
    change Y (γ (u*c)) ≠ 0
    rw [he _ (h.surface hq)]
    exact smul_ne_zero hc.ne' (h.regular _ hq)
  intro u hu
  exact h.inside _ ⟨(div_lt_iff₀ hc).mp hu.1,(lt_div_iff₀ hc).mp hu.2⟩

theorem Marked.faster (h : Marked X H x y z) (hc : 0 < c) (he : speeds X Y c) :
    Marked Y H x y z := by
  obtain ⟨t,γ,h,h₀,h₁,u,hu,heq⟩ := h
  have hf := h.faster hc he
  rw [zero_div] at hf
  exact ⟨t/c,Sphere.faster c γ,hf,by simpa [Sphere.faster] using h₀,
    (faster_div hc _ _).trans h₁,u/c,⟨div_nonneg hu.1 hc.le,div_le_div_of_nonneg_right hu.2 hc.le⟩,
    (faster_div hc _ _).trans heq⟩

theorem reflect_smul (n z : Space) (c : ℝ) : reflect n (c • z) = c • reflect n z := by
  unfold reflect
  rw [dot_smul]
  module

theorem velocity_smul (p : Plane) (z : Space) (c : ℝ) : velocity p (c • z) = c • velocity p z := by
  apply Prod.ext <;> dsimp [velocity] <;> ring

theorem speeds.chart (he : speeds X Y c) (hn : n ∈ globe) (z : Plane) :
    chartField n Y z = c • chartField n X z := by
  unfold chartField
  rw [he _ (paint_visible hn z).1,reflect_smul,velocity_smul]

namespace Itinerary

theorem leg_speed {V W : Plane → Plane} {K : Set Plane} {u v : Plane}
    (h : Returns.Leg V K u v) (hc : 0 < c) (he : ∀ z, W z = c • V z) :
    Returns.Leg W K u v := by
  obtain ⟨i,h⟩ := h
  refine ⟨i,?_⟩
  have hk := Recovery.runs_speed continuousOn_const (fun _ _ => hc) (fun z _ => he z) h
  obtain ⟨t,γ,ht,h₀,h₁,hu⟩ := hk
  refine ⟨t,γ,ht,h₀,h₁,fun s hs => ?_⟩
  obtain ⟨hd,hm,hne⟩ := hu _ hs
  refine ⟨hd,hm,?_⟩
  rw [he,map_smul]
  exact smul_ne_zero hc.ne' hne

theorem chain_speed {V W : Plane → Plane} {K : Set Plane} {u v : Plane} {k : ℕ}
    (h : Returns.Chain V K k u v) (hc : 0 < c) (he : ∀ z, W z = c • V z) :
    Returns.Chain W K k u v := by
  induction k generalizing u v with
  | zero => exact leg_speed h hc he
  | succ k ih =>
    rcases h with h | ⟨z,hz,h,h'⟩
    · exact .inl (ih h)
    exact .inr ⟨z,hz,ih h,ih h'⟩

theorem Report.faster {k : ℕ} (h : Report X H k x y) (hc : 0 < c) (he : speeds X Y c) :
    Report Y H k x y := by
  obtain ⟨n,hn,u,v,hx,hy,h⟩ := h
  exact ⟨n,hn,u,v,hx,hy,chain_speed h hc (he.chart hn)⟩

variable {A : Type} {a : A} {bs : List (Block A)}

theorem Tracks.faster (h : Tracks a γ bs s t) (hc : 0 < c) :
    Tracks a (Sphere.faster c γ) bs (s/c) (t/c) := by
  induction bs generalizing s with
  | nil => exact congrArg (fun q : ℝ => q/c) h
  | cons b bs ih =>
    obtain ⟨r,hr,h₀,hi,h₁,hrest⟩ := h
    refine ⟨r/c,div_lt_div_of_pos_right hr hc,?_,?_,?_,ih hrest⟩
    · rwa [faster_div hc]
    · intro u hu
      exact hi _ ⟨(div_lt_iff₀ hc).mp hu.1,(lt_div_iff₀ hc).mp hu.2⟩
    rwa [faster_div hc]

theorem Realizes.faster (h : Realizes X a bs x y) (hc : 0 < c) (he : speeds X Y c) :
    Realizes Y a bs x y := by
  obtain ⟨t,γ,h,h₀,h₁,htrack⟩ := h
  have h' := h.faster hc he
  have ht' := htrack.faster hc
  rw [zero_div] at h' ht'
  exact ⟨t/c,Sphere.faster c γ,h',by simpa [Sphere.faster] using h₀,
    (faster_div hc _ _).trans h₁,ht'⟩

end Itinerary
end Speissegger.Sphere
