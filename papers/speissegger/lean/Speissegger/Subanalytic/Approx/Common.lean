module

public import Speissegger.Subanalytic.Approx.Kernel

/-! # Simultaneous representation in one affine coordinate -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


structure Shared (D : Coordinate K v) (f : X → ℝ) where
  A : Kernel K D.y
  G : X → ℝ
  gain : K.mem G
  unit : A.value ≠ 0
  identity : ∀ᶠ x in p.l, f x = G x * A.eval D.z x

def Shared.data {D : Coordinate K v} (h : Shared D f) : Data K v f :=
  ⟨D,h.A,h.G,h.gain,h.unit,h.identity⟩

theorem Data.transport (H : Data K v f) (C : Coordinate K v) (hc : H.D.smaller C) :
    Nonempty (Shared C f) := by
  let D := H.D
  obtain ⟨a,ha,hb⟩ := D.change C hc
  let L := Kernel.base K C.y (K.div C.hr D.hr) ha
  let M := Kernel.base K C.y (K.div (K.sub C.hb D.hb) D.hr) hb
  let J := M.add (L.mul (Kernel.coordinate K C.y))
  have he : J.value = D.y := sub_add_cancel _ _
  let A := H.A.compose J he
  have hu : A.value ≠ 0 := by
    change H.A.F (H.A.q,J.value) ≠ 0
    rw [he]
    exact H.unit
  refine ⟨⟨A,H.G,H.gain,hu,?_⟩⟩
  filter_upwards [H.identity,D.transfer C] with x hx hh
  change f x = H.G x * H.A.F (H.A.β x,D.offset C x + D.ratio C x * C.z x)
  rw [← hh]
  exact hx

theorem common {ι : Type} [Fintype ι] (h : Approximable K v) {f : ι → X → ℝ}
    (hf : ∀ i, Represented K v (f i)) :
    ∃ D : Coordinate K v, ∀ i, Nonempty (Shared D (f i)) := by
  let F i := (hf i).some
  obtain ⟨D,hD⟩ := Coordinate.smallest h (fun i => (F i).D)
  exact ⟨D,fun i => (F i).transport D (hD i)⟩

theorem pair (h : Approximable K v) (hf : Represented K v f) (hg : Represented K v g) :
    ∃ D : Coordinate K v, Nonempty (Shared D f) ∧ Nonempty (Shared D g) := by
  let q := fun b : Bool => cond b f g
  have hq : ∀ b, Represented K v (q b) := by
    rintro (_ | _)
    · exact hg
    exact hf
  obtain ⟨D,hD⟩ := common h hq
  exact ⟨D,hD true,hD false⟩

end Approx
end Speissegger.Subanalytic
