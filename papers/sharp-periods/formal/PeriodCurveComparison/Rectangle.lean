module

public import PeriodCurveComparison.Ladder
public import PeriodCurveComparison.Motion

@[expose] public section

/-!
# Every pole between the integration paths can be moved to a puncture or infinity
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Ladder
open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s)

def gap (x : ℝ) : Set ℝ := {z | ∀ i, (x < C.value i ∧ z < C.value i) ∨
  (C.value i < x ∧ C.value i < z)}

theorem gap_self {x : ℝ} (hx : ∀ i, x ≠ C.value i) : x ∈ gap C x :=
  fun i => (lt_or_gt_of_ne (hx i)).imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩)

theorem gap_connected (x : ℝ) : IsPreconnected (gap C x) := by
  apply Set.OrdConnected.isPreconnected
  refine ⟨fun a ha b hb z hz i => ?_⟩
  rcases ha i with ⟨h,e⟩ | ⟨h,e⟩
  · rcases hb i with ⟨_,f⟩ | ⟨f,_⟩
    · exact Or.inl ⟨h,hz.2.trans_lt f⟩
    · exact (h.not_gt f).elim
  · exact Or.inr ⟨h,e.trans_le hz.1⟩

theorem neighboring {x : ℝ} (hx : ∀ i, x ≠ C.value i) (R : ℝ) :
    (∃ u ∈ gap C x, R < |u|) ∨ ∃ p ∈ s, (C.turn*p).re ∈ gap C x := by
  let l := Finset.univ.filter fun i => C.value i < x
  let r := Finset.univ.filter fun i => x < C.value i
  have hl (i) : i ∈ l ↔ C.value i < x := by simp [l]
  have hr (i) : i ∈ r ↔ x < C.value i := by simp [r]
  by_cases h : l.Nonempty
  swap
  · let a := min x (-R-1)
    have he (i) : x < C.value i := (lt_or_gt_of_ne (hx i)).resolve_right
      (fun f => h ⟨i,(hl i).mpr f⟩)
    exact Or.inl ⟨a,fun i => Or.inl ⟨he i,(min_le_left ..).trans_lt (he i)⟩,
      by have := min_le_right x (-R-1); have := neg_le_abs a; dsimp [a] at *; linarith⟩
  by_cases k : r.Nonempty
  swap
  · let a := max x (R+1)
    have he (i) : C.value i < x := (lt_or_gt_of_ne (hx i)).resolve_left
      (fun f => k ⟨i,(hr i).mpr f⟩)
    exact Or.inl ⟨a,fun i => Or.inr ⟨he i,(he i).trans_le (le_max_left ..)⟩,
      (lt_add_one R).trans_le ((le_max_right ..).trans (le_abs_self a))⟩
  obtain ⟨i,hi,ei⟩ := l.exists_max_image C.value h
  obtain ⟨j,hj,ej⟩ := r.exists_min_image C.value k
  obtain ⟨p,hp,f,g⟩ := C.separate (((hl i).mp hi).trans ((hr j).mp hj))
  refine Or.inr ⟨p,hp,fun a => ?_⟩
  rcases lt_or_gt_of_ne (hx a) with e | e
  · exact Or.inl ⟨e,g.trans_le (ej a ((hr a).mpr e))⟩
  · exact Or.inr ⟨e,(ei a ((hl a).mpr e)).trans_lt f⟩

theorem movable {x y : ℝ} (hx : ∀ i, x ≠ C.value i) (hy : |y| < H C) :
    xy C x y ∈ Runge.good (trace C) s := by
  let W := gap C x ×ˢ Ioo (- H C) (H C)
  let V := uncurry (xy C) '' W
  have ho : ∀ z ∈ V, ∀ i, z ≠ trace C i := by
    rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact off C (fun i => (ha i).elim (fun h => h.2.ne) (fun h => h.2.ne')) (abs_lt.mpr hb)
  have hc : Continuous (uncurry (xy C)) := by unfold uncurry xy; fun_prop
  apply Runge.motion (trace C) (((gap_connected C x).prod isPreconnected_Ioo).image _ hc.continuousOn)
    ho _ ⟨(x,y),⟨gap_self C hx,abs_lt.mp hy⟩,rfl⟩
  obtain ⟨R,hR⟩ := Runge.exterior (trace C) s
  rcases neighboring C hx (‖C.turn‖*R) with ⟨a,ha,he⟩ | ⟨p,hp,he⟩
  · refine ⟨xy C a y,⟨(a,y),⟨ha,abs_lt.mp hy⟩,rfl⟩,hR _ ?_⟩
    have e := Complex.abs_re_le_norm (C.turn * xy C a y)
    rw [real_xy,norm_mul] at e
    exact lt_of_mul_lt_mul_left (he.trans_le e) (norm_nonneg _)
  · have hv : p ∈ V := ⟨((C.turn*p).re,(C.turn*p).im),⟨he,abs_lt.mp (bound C hp)⟩,recover C p⟩
    exact ⟨p,hv,Runge.puncture _ hp (ho p hv)⟩

end Ladder

end SharpPeriods.CurveComparison
