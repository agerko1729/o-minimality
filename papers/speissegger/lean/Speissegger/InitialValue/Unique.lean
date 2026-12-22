module

public import Speissegger.InitialValue.Lift

/-!
# Agreement and extension of scalar segments

Positive segments concatenate by the trajectory equation. On overlaps
the planar field is locally Lipschitz. This permits reversal of either
segment before the two reachability relations are composed.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.InitialValue
open Question

set_option autoImplicit false

variable {D : Set Plane} {f : Plane → ℝ} {x y z : Plane}

theorem smooth_velocity (ho : IsOpen D) (hf : ContDiffOn ℝ 1 f D) (hx : x ∈ D) :
    ContDiffAt ℝ 1 (velocity f) x :=
  contDiffAt_const.prodMk (hf.contDiffAt (ho.mem_nhds hx))

theorem agree (ho : IsOpen D) (hf : ContDiffOn ℝ 1 f D) {S : Set ℝ} (hs : S.OrdConnected)
    {u v : ℝ → ℝ} (hu : ∀ t ∈ S, Solves D f u t) (hv : ∀ t ∈ S, Solves D f v t)
    {s : ℝ} (hm : s ∈ S) (he : u s = v s) : EqOn u v S := by
  have H {w : ℝ → ℝ} (hw : ∀ t ∈ S, Solves D f w t) (t : ℝ) (ht : t ∈ S) :
      COne.Solution (velocity f) (fun r => (r, w r)) t :=
    ⟨(hw t ht).lift, smooth_velocity ho hf (hw t ht).1⟩
  have h := COne.Solution.uniqueOn hs (H hu) (H hv) hm (by simp [he])
  exact fun _ ht => congrArg Prod.snd (h ht)

theorem Reaches.unique (h : Reaches D f x y) (k : Reaches D f x z) (ho : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (he : y.1 = z.1) : y = z := by
  obtain ⟨u, hx, hy, hu⟩ := h
  obtain ⟨v, hx', hz, hv⟩ := k
  rw [← he] at hz hv
  have H := agree ho hf ordConnected_uIcc hu hv left_mem_uIcc (hx.trans hx'.symm)
  exact Prod.ext he (hy.symm.trans ((H right_mem_uIcc).trans hz))

theorem Reaches.between (h : Reaches D f x y) {t : ℝ} (ht : t ∈ uIcc x.1 y.1) :
    ∃ r, Reaches D f x (t,r) ∧ Reaches D f (t,r) y := by
  obtain ⟨v, hx, hy, hv⟩ := h
  exact ⟨v t, ⟨v,hx,rfl,fun _ hs => hv _ (uIcc_subset_uIcc_left ht hs)⟩,
    ⟨v,rfl,hy,fun _ hs => hv _ (uIcc_subset_uIcc_right ht hs)⟩⟩

theorem Reaches.through (h : Reaches D f x y) (k : Reaches D f x z) (ho : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (hz : z.1 ∈ uIcc x.1 y.1) : Reaches D f z y := by
  obtain ⟨r, h₁, h₂⟩ := h.between hz
  rw [h₁.unique k ho hf rfl] at h₂
  exact h₂

theorem Reaches.trans (h : Reaches D f x y) (k : Reaches D f y z)
    (ho : IsOpen D) (hf : ContDiffOn ℝ 1 f D) : Reaches D f x z := by
  have pos {p q r : Plane} (hp : Reaches D f p q) (hq : Reaches D f q r)
      (hl : p.1 ≤ r.1) : Reaches D f p r := by
    rcases le_or_gt q.1 p.1 with hm | hm
    · exact hq.through hp.symm ho hf (mem_uIcc_of_le hm hl)
    rcases le_or_gt r.1 q.1 with hn | hn
    · exact (hp.symm.through hq ho hf (by rw [uIcc_comm]; exact mem_uIcc_of_le hl hn)).symm
    exact reaches_of_runs ((hp.runs hm).trans (hq.runs hn))
  rcases le_total x.1 z.1 with hl | hl
  · exact pos h k hl
  exact (pos k.symm h.symm hl).symm

end Speissegger.InitialValue
