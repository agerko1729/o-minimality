module

public import Speissegger.Analytic.Hits
public import Speissegger.Analytic.Bounds

@[expose] public section

/-! # Uniqueness of the physical endpoint in a chart -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Analytic
open Recovery Itinerary

set_option autoImplicit false

local notation "O" => Metric.ball (0 : Plane) 1

/-- The restrictions on the two open arcs may differ. -/
theorem unique_endpoint {X : Plane → Plane} {D Y : Set Plane} {u v : ℝ → Plane} {T U : ℝ}
    {H K : Set Plane} (hX : AnalyticOnNhd ℝ X D)
    (hu : Segment X H u 0 T) (hv : Segment X K v 0 U) (h₀ : u 0 = v 0)
    (hD : MapsTo u (Icc 0 T) D) (kD : MapsTo v (Icc 0 U) D)
    (hy : u T ∈ Y) (hz : v U ∈ Y)
    (ha : ∀ s ∈ Ioo 0 T, u s ∉ Y) (ka : ∀ s ∈ Ioo 0 U, v s ∉ Y) :
    T = U ∧ u T = v U := by
  let F := fun w : ℝ × Plane => X w.2
  have hA (w : ℝ × Plane) (hw : w.2 ∈ D) : AnalyticAt ℝ F w :=
    (hX _ hw).comp_of_eq analyticAt_snd rfl
  have H (t) (ht : t ∈ Icc 0 (min T U)) : GermFlow.Solution F 0 u t := by
    have hi := Icc_subset_Icc_right (min_le_left T U) ht
    exact ⟨hu.deriv _ hi,hA _ (hD hi)⟩
  have G (t) (ht : t ∈ Icc 0 (min T U)) : GermFlow.Solution F 0 v t := by
    have hi := Icc_subset_Icc_right (min_le_right T U) ht
    exact ⟨hv.deriv _ hi,hA _ (kD hi)⟩
  have he := GermFlow.Solution.unique H G h₀ (right_mem_Icc.mpr (le_min hu.lt.le hv.lt.le))
  rcases lt_trichotomy T U with hl | rfl | hr
  · rw [min_eq_left hl.le] at he
    exact (ka _ ⟨hu.lt,hl⟩ (he ▸ hy)).elim
  · exact ⟨rfl,by simpa only [min_self] using he⟩
  rw [min_eq_right hr.le] at he
  exact (ha _ ⟨hv.lt,hr⟩ (he.symm ▸ hz)).elim

variable {A : Type} {V : A × Plane → Plane} {B : Set A} {a : A}
  {x y z : Plane} {H K Y : Set (A × Plane)}

theorem hits_unique (ha : AnalyticOnNhd ℝ (fun q => V (a,q)) O)
    (hs : within B H) (ks : within B K)
    (h : (a,x,y) ∈ hits B V H Y) (k : (a,x,z) ∈ hits B V K Y) : y = z := by
  obtain ⟨hB,hx,hy,hy',T,u,hu,h₀,h₁⟩ := h
  obtain ⟨_,_,hz,hz',U,v,hv,k₀,k₁⟩ := k
  have hD := segment_maps hu (h₀.symm ▸ hx) (h₁.symm ▸ connecting_subset _ _ _ hy')
    (sdiff_subset.trans (hs a hB))
  have kD := segment_maps hv (k₀.symm ▸ hx) (k₁.symm ▸ connecting_subset _ _ _ hz')
    (sdiff_subset.trans (ks a hB))
  have hh := unique_endpoint (Y := sliceAt Y a) ha hu hv (h₀.trans k₀.symm) hD kD
    (h₁.symm ▸ hy) (k₁.symm ▸ hz) (fun t ht => (hu.inside t ht).2) (fun t ht => (hv.inside t ht).2)
  exact h₁.symm.trans (hh.2.trans k₁)

theorem firstGraph_unique (ha : AnalyticOnNhd ℝ (fun q => V (a,q)) O)
    {E F : Set (A × Ends)} {bs cs : List (Block A)} (hB : a ∈ B) (hn : bs ≠ []) (kn : cs ≠ [])
    (hb : ∀ b ∈ bs, Boxed B b) (kb : ∀ b ∈ cs, Boxed B b)
    (h : (a,x,y) ∈ firstGraph V E bs Y) (k : (a,x,z) ∈ firstGraph V F cs Y) : y = z := by
  obtain ⟨_,hy,T,u,hu,h₀,h₁,ht,hi⟩ := h
  obtain ⟨_,hz,U,v,hv,k₀,k₁,kt,ki⟩ := k
  have hh := unique_endpoint (Y := sliceAt Y a) ha hu hv (h₀.trans k₀.symm)
    (boxed_tracks hB hn hb ht) (boxed_tracks hB kn kb kt) (h₁.symm ▸ hy) (k₁.symm ▸ hz) hi ki
  exact h₁.symm.trans (hh.2.trans k₁)

end Speissegger.Analytic
