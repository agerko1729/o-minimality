module

public import Speissegger.Prepare.Active

@[expose] public section

/-!
# Analytic state families with a possibly singular base multiplier

Dividing the smaller multiplier by the larger permits arbitrary sums.
We only require identities on the selected open planar pieces.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type}

def Family (U : Generic α) (z : Point α → ℝ) (y : ℝ) (f : Point α → ℝ) :=
  ∃ (r : RealAt α) (A : Kernel U y), Factor U r ∧
    ∀ᶠ x in U.tested, f x = r (project x) * A.eval z x

namespace Family

variable {U : Generic α} {z : Point α → ℝ} {y : ℝ} {f g : Point α → ℝ}

theorem congr (h : Family U z y f) (he : f =ᶠ[U.tested] g) : Family U z y g := by
  obtain ⟨r,A,hr,ha⟩ := h
  exact ⟨r,A,hr,he.symm.trans ha⟩

theorem kernel (A : Kernel U y) : Family U z y (A.eval z) :=
  ⟨fun _ => 1,A,Factor.const _ _,.of_forall fun _ => (one_mul _).symm⟩

theorem coordinate : Family U z y z := kernel (Kernel.coordinate U y)

theorem base {s : RealAt α} (h : Factor U s) : Family U z y (fun x => s (project x)) :=
  ⟨s,Kernel.base (Bounded.const U 1) y,h,.of_forall fun _ => (mul_one _).symm⟩

theorem mul (h : Family U z y f) (k : Family U z y g) : Family U z y (f*g) := by
  obtain ⟨r,A,hr,ha⟩ := h
  obtain ⟨s,B,hs,hb⟩ := k
  refine ⟨r*s,A.mul B,hr.mul hs,?_⟩
  filter_upwards [ha,hb] with x hx hy
  change f x * g x = r (project x) * s (project x) * (A.eval z x * B.eval z x)
  rw [hx,hy]
  ring

theorem add_of_le {r s : RealAt α} {A B : Kernel U y} (hr : Factor U r)
    (hs : Factor U s) (ha : ∀ᶠ x in U.tested, f x = r (project x) * A.eval z x)
    (hb : ∀ᶠ x in U.tested, g x = s (project x) * B.eval z x)
    (hle : ∀ᶠ t in U.line, |s t| ≤ |r t|) : Family U z y (f+g) := by
  rcases hr.either with h | h
  · refine ⟨s,B,hs,?_⟩
    filter_upwards [ha,hb,U.from_base.eventually h] with x e k l
    simp [e,k,l]
  obtain ⟨l,hl⟩ := hr.divided hs hle
  refine ⟨r,A.add ((Kernel.base hl y).mul B),hr,?_⟩
  filter_upwards [ha,hb,U.from_base.eventually h] with x e k hn
  change f x + g x = r (project x) *
    (A.eval z x + s (project x) / r (project x) * B.eval z x)
  rw [e,k]
  field_simp

theorem add (h : Family U z y f) (k : Family U z y g) : Family U z y (f+g) := by
  obtain ⟨r,A,hr,ha⟩ := h
  obtain ⟨s,B,hs,hb⟩ := k
  by_cases hh : ∀ᶠ t in U.line, |s t| ≤ |r t|
  · exact add_of_le hr hs ha hb hh
  rw [add_comm]
  exact add_of_le hs hr hb ha ((Ultrafilter.eventually_not.mpr hh).mono fun _ h => le_of_not_ge h)

theorem neg (h : Family U z y f) : Family U z y (-f) := by
  obtain ⟨r,A,hr,ha⟩ := h
  exact ⟨-r,A,hr.neg,ha.mono fun _ e => by simp [e]⟩

theorem sub (h : Family U z y f) (k : Family U z y g) : Family U z y (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem change {v : Point α → ℝ} {b : ℝ} (h : Family U z y f)
    (D : Kernel U b) (he : D.value = y) (hd : z =ᶠ[U.tested] D.eval v) :
    Family U v b f := by
  obtain ⟨r,A,hr,ha⟩ := h
  refine ⟨r,A.compose D he,hr,?_⟩
  filter_upwards [ha,hd] with x e k
  change f x = r (project x) * A.F (A.β (project x),D.eval v x)
  rw [← k]
  exact e

theorem normalized (hf : Family U z y f) (hz : Tendsto z U.tested (𝓝 y)) :
    f =ᶠ[U.tested] 0 ∨ ∃ (r : RealAt α) (A : Kernel U y), Factor U r ∧
      (∀ᶠ t in U.base, r t ≠ 0) ∧ A.active ∧
      ∀ᶠ x in U.tested, f x = r (project x) * A.eval z x := by
  obtain ⟨r,A,hr,ha⟩ := hf
  rcases hr.either with h | h
  · left
    filter_upwards [ha,U.from_base.eventually h] with x hx he
    simp [hx,he]
  rcases A.normalize hz with hh | ⟨s,B,hs,hn,he,hb⟩
  · left
    filter_upwards [ha,hh] with x hx he
    simp [hx,he]
  right
  refine ⟨r*s,B,hr.mul hs,(h.and hn).mono fun _ e => mul_ne_zero e.1 e.2,he,?_⟩
  filter_upwards [ha,hb] with x e k
  simp [e,k,mul_assoc]

end Family
end Speissegger.Prepare
