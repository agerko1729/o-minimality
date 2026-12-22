module

public import Speissegger.InitialValue.Question
public import Speissegger.COne.Unique
public import Dulac.Dynamics.Transitions
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Positive scalar passages and planar trajectories

The vector field with components 1 and f advances its first coordinate
by the elapsed time. The calculation does not need regularity of f.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Dulac.Surface
namespace Speissegger.InitialValue
open Question

set_option autoImplicit false

def velocity {E : Type} (f : E → ℝ) (z : E) : Plane := (1, f z)

variable {D : Set Plane} {f : Plane → ℝ} {u : ℝ → ℝ} {x y z : Plane}

theorem Solves.lift {t : ℝ} (h : Solves D f u t) :
    HasDerivAt (fun s => (s, u s)) (velocity f (t, u t)) t :=
  (hasDerivAt_id' t).prodMk h.2

theorem clock {J : Set ℝ} {γ : ℝ → Plane} {s : ℝ} (hj : J.OrdConnected) (hs : s ∈ J)
    (hd : ∀ t ∈ J, HasDerivAt γ (velocity f (γ t)) t) :
    ∀ t ∈ J, (γ t).1 = t - s + (γ s).1 := by
  let X := fun _ : ℝ => (1 : ℝ)
  have hg (t) (ht : t ∈ J) : COne.Solution X (fun t => (γ t).1) t :=
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht), contDiffAt_const⟩
  have hw (t) (_ : t ∈ J) : COne.Solution X (fun t => t - s + (γ s).1) t :=
    ⟨((hasDerivAt_id' t).sub_const s).add_const (γ s).1, contDiffAt_const⟩
  exact fun _ ht => COne.Solution.uniqueOn hj hg hw hs (by simp) ht

theorem Reaches.symm (h : Reaches D f x y) : Reaches D f y x := by
  obtain ⟨v, hx, hy, hv⟩ := h
  exact ⟨v, hy, hx, by rw [uIcc_comm]; exact hv⟩

theorem Reaches.start (h : Reaches D f x y) : x ∈ D := by
  obtain ⟨v, hx, _, hv⟩ := h
  simpa only [hx, Prod.eta] using (hv _ left_mem_uIcc).1

theorem Reaches.self (hx : x ∈ D) : Reaches D f x x := by
  let v := fun t => x.2 + (t - x.1) * f x
  have he : v x.1 = x.2 := by simp [v]
  have hd : HasDerivAt v (f x) x.1 := by
    simpa [v] using (((hasDerivAt_id' x.1).sub_const x.1).mul_const (f x)).const_add x.2
  refine ⟨v, he, he, ?_⟩
  simp only [uIcc_self, forall_mem_singleton, Solves, he, Prod.eta]
  exact ⟨hx, hd⟩

theorem Reaches.eq_of_fst_eq (h : Reaches D f x y) (he : x.1 = y.1) : x = y := by
  obtain ⟨v, hx, hy, _⟩ := h
  exact Prod.ext he (hx.symm.trans ((congrArg v he).trans hy))

theorem Reaches.runs (h : Reaches D f x y) (hl : x.1 < y.1) :
    Runs (velocity f) D x y := by
  obtain ⟨v, hx, hy, hv⟩ := h
  rw [uIcc_of_le hl.le] at hv
  refine ⟨y.1 - x.1, fun t => (t + x.1, v (t + x.1)), sub_pos.mpr hl, by simp [hx],
    by simp [hy], ?_⟩
  intro t ht
  have hm := hv (t + x.1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨hm.lift.comp_add_const t x.1, hm.1⟩

theorem reaches_of_runs (h : Runs (velocity f) D x y) : Reaches D f x y := by
  obtain ⟨T, γ, hT, hx, hy, hg⟩ := h
  have ht (t) (h : t ∈ Icc 0 T) : (γ t).1 = t + x.1 := by
    simpa [hx] using clock ordConnected_Icc (left_mem_Icc.mpr hT.le) (fun s hs => (hg s hs).1) t h
  have he : y.1 - x.1 = T := by
    have hh := ht T (right_mem_Icc.mpr hT.le)
    rw [hy] at hh
    linarith
  have hl : x.1 ≤ y.1 := by linarith
  let v := fun s => (γ (s - x.1)).2
  refine ⟨v, by simp [v,hx], by simp [v,he,hy], ?_⟩
  rw [uIcc_of_le hl]
  intro s hs
  have hm : s - x.1 ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  have hp : (s, v s) = γ (s - x.1) :=
    Prod.ext (by rw [ht _ hm, sub_add_cancel]) rfl
  rw [Solves, hp]
  refine ⟨(hg _ hm).2, ?_⟩
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    ((hg _ hm).1.comp_sub_const s x.1)

/-- Forward and backward positive passages plus the valid diagonal. -/
theorem reaches_iff :
    Reaches D f x y ↔ Runs (velocity f) D x y ∨ Runs (velocity f) D y x ∨ x ∈ D ∧ x = y := by
  constructor
  · intro h
    rcases lt_trichotomy x.1 y.1 with hl | he | hl
    · exact .inl (h.runs hl)
    · exact .inr (.inr ⟨h.start, h.eq_of_fst_eq he⟩)
    exact .inr (.inl (h.symm.runs hl))
  rintro (h | h | ⟨hx, rfl⟩)
  · exact reaches_of_runs h
  · exact (reaches_of_runs h).symm
  exact Reaches.self hx

end Speissegger.InitialValue
