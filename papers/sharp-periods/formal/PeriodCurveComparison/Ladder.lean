module

public import PeriodCurveComparison.Equations
public import PeriodAlgebraicBundleLine.Rotation

@[expose] public section

/-!
# Integration paths on the two sides of the cut
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Ladder
open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s)

abbrev Index (s : Finset ℂ) := Fin (s.card+1)
abbrev Edge (s : Finset ℂ) := Bool × Index s × Bool
abbrev I := Icc (0:ℝ) 1

def H := 1 + ∑ z ∈ s, |(C.turn*z).im|

theorem pos : 0 < H C := by unfold H; positivity

theorem bound {p : ℂ} (hp : p ∈ s) : |(C.turn*p).im| < H C := by
  have h := Finset.single_le_sum (fun z (_ : z ∈ s) => abs_nonneg (C.turn*z).im) hp
  unfold H
  linarith

def xy (x y : ℝ) := ((x:ℂ) + (y:ℂ)*Complex.I) / C.turn

@[simp] theorem real_xy (x y) : (C.turn * xy C x y).re = x := by
  rw [xy,mul_div_cancel₀ _ C.turn_ne]
  simp
@[simp] theorem imag_xy (x y) : (C.turn * xy C x y).im = y := by
  rw [xy,mul_div_cancel₀ _ C.turn_ne]
  simp
@[simp] theorem recover (z) : xy C (C.turn*z).re (C.turn*z).im = z := by
  rw [xy,Complex.re_add_im,mul_div_cancel_left₀ _ C.turn_ne]

def height (u : Bool) := if u then H C else - H C
def base (u : Bool) := xy C 0 (height C u)
def origin (e : Edge s) := if e.2.2 then C.sample e.2.1 else base C e.1
def speed (e : Edge s) := if e.2.2 then base C e.1 else C.sample e.2.1
def path (e : Edge s) (t : ℝ) := origin C e + (t:ℂ) * speed C e

theorem vertical (u i t) : path C (u,i,true) t = xy C (C.value i) (t * height C u) := by
  simp [path,origin,speed,base,Cut.sample,xy]
  ring

theorem horizontal (u i t) : path C (u,i,false) t = xy C (t * C.value i) (height C u) := by
  simp [path,origin,speed,base,Cut.sample,xy]
  ring

theorem avoids (i) {p : ℂ} (hp : p ∈ s) : C.value i ≠ (C.turn*p).re := by
  obtain ⟨hu,hl⟩ := C.sample_mem i
  rw [C.above] at hu
  rw [C.below] at hl
  intro eq
  have he : (C.turn*C.sample i).re = (C.turn*p).re := by rw [C.re,C.at_sample,eq]
  exact (hu _ hp he).not_gt (hl _ hp he)

theorem stays (e : Edge s) (t : ℝ) : path C e t ∈ C.U e.1 := by
  rcases e with ⟨u,i,b⟩
  change path C (u,i,b) t ∈ C.U u
  cases b
  · rw [horizontal]
    cases u
    · rw [C.below]
      intro p hp _
      rw [imag_xy]
      exact (abs_lt.mp (bound C hp)).1
    · rw [C.above]
      intro p hp _
      rw [imag_xy]
      exact (abs_lt.mp (bound C hp)).2
  · rw [vertical]
    cases u
    · rw [C.below]
      exact fun p hp he => (avoids C i hp (by simpa only [real_xy] using he)).elim
    · rw [C.above]
      exact fun p hp he => (avoids C i hp (by simpa only [real_xy] using he)).elim

theorem base_mem (u : Bool) : base C u ∈ C.U u := by simpa [path,origin] using stays C (u,0,false) 0

def trace : C(Edge s × I,ℂ) :=
  ⟨fun a => path C a.1 a.2,continuous_prod_of_discrete_left.mpr fun _ => by unfold path; fun_prop⟩

theorem off {x y : ℝ} (hx : ∀ i, x ≠ C.value i) (hy : |y| < H C) :
    ∀ i, xy C x y ≠ trace C i := by
  rintro ⟨⟨u,i,b⟩,t⟩ he
  change xy C x y = path C (u,i,b) t at he
  cases b
  · rw [horizontal] at he
    have e := congrArg (fun z => (C.turn*z).im) he
    simp only [imag_xy] at e
    cases u <;> simp [e,height,abs_of_pos (pos C)] at hy
  · rw [vertical] at he
    exact hx i (by simpa only [real_xy] using congrArg (fun z => (C.turn*z).re) he)

end Ladder

end SharpPeriods.CurveComparison
