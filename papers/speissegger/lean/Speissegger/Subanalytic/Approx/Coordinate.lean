module

public import Speissegger.Subanalytic.Tuple

/-!
# Comparable scales around base centres

The coordinate is affine in the new variable. Among finitely many
bounded coordinates one of smallest scale determines all the
others by base changes with finite limiting coefficients.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}


def Approximable (K : Algebra p) (v : X → ℝ) : Prop :=
  ∀ b, K.mem b → ∃ (r : X → ℝ) (a : ℝ), K.mem r ∧ (∀ᶠ x in p.l, r x ≠ 0) ∧
    a ≠ 0 ∧ Tendsto (fun x => (v x - b x) / r x) p.l (𝓝 a)

namespace Approx

structure Coordinate (K : Algebra p) (v : X → ℝ) where
  b : X → ℝ
  r : X → ℝ
  hb : K.mem b
  hr : K.mem r
  nz : ∀ᶠ x in p.l, r x ≠ 0
  y : ℝ
  limit : Tendsto (fun x => (v x-b x)/r x) p.l (𝓝 y)

namespace Coordinate

variable (D C : Coordinate K v)

def z (x : X) := (v x - D.b x) / D.r x

theorem origin (h : Approximable K v) :
    ∃ D : Coordinate K v, D.b = 0 ∧ D.y ≠ 0 := by
  obtain ⟨r,a,hr,hn,ha,ht⟩ := h 0 (K.const 0)
  exact ⟨⟨0,r,K.const 0,hr,hn,a,ht⟩,rfl,ha⟩

theorem identity : ∀ᶠ x in p.l, v x = D.b x + D.r x * D.z x := by
  filter_upwards [D.nz] with x hn
  rw [z,mul_div_cancel₀ _ hn]
  ring

def smaller := ∀ᶠ x in p.u, |C.r x| ≤ |D.r x|

theorem smallest {ι : Type} [Fintype ι] (h : Approximable K v) (D : ι → Coordinate K v) :
    ∃ C : Coordinate K v, ∀ i, (D i).smaller C := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · obtain ⟨C,_⟩ := origin h
    exact ⟨C,fun i => isEmptyElim i⟩
  obtain ⟨j,hj⟩ := Prepare.maximal_index p.u (fun x i => -|(D i).r x|)
  exact ⟨D j,fun i => hj.mono fun _ h => neg_le_neg_iff.mp (h i)⟩

def ratio := C.r / D.r
def offset := (C.b - D.b) / D.r

theorem transfer : ∀ᶠ x in p.l, D.z x = D.offset C x + D.ratio C x * C.z x := by
  filter_upwards [C.identity] with x hx
  change (v x-D.b x)/D.r x = (C.b x-D.b x)/D.r x + (C.r x/D.r x) * C.z x
  rw [hx]
  ring

theorem change (h : D.smaller C) :
    ∃ a, Tendsto (D.ratio C) p.l (𝓝 a) ∧ Tendsto (D.offset C) p.l (𝓝 (D.y - a * C.y)) := by
  obtain ⟨a,ha⟩ := K.divided D.hr C.hr h
  refine ⟨a,ha,(D.limit.sub (ha.mul C.limit)).congr' ?_⟩
  filter_upwards [D.transfer C] with x he
  exact sub_eq_iff_eq_add.mpr he

end Coordinate
end Approx
end Speissegger.Subanalytic
