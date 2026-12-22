module

public import Speissegger.Subanalytic.Approx.Kernel
public import Speissegger.Descent.Depress

/-! # Change the affine centre to remove the penultimate coefficient -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


variable {k : ℕ}

structure Reduced (D : Coordinate K v) (A : Kernel K D.y) (k : ℕ) where
  C : Coordinate K v
  limit : C.y = 0
  c : X → Fin k → ℝ
  hc : K.Maps c
  small : Tendsto c p.l (𝓝 0)
  penultimate : ∀ i, i.val+1=k → ∀ᶠ x in p.l, c x i = 0
  T : Kernel K 0
  unit : T.value ≠ 0
  identity : ∀ᶠ x in p.l,
    A.eval D.z x = (∑ i, c x i * C.z x ^ i.val) + C.z x ^ k * T.eval C.z x

theorem Kernel.recenter (D : Coordinate K v) (A : Kernel K D.y)
    (ho : Descent.Order A.F A.q D.y k) (hk : 0 < k) : Nonempty (Reduced D A k) := by
  have : CompleteSpace A.E.X := FiniteDimensional.complete ℝ _
  let B := (ho.depress A.analytic hk).some
  let g := B.center ∘ A.β
  have hg : K.mem g := K.analytic A.bounded A.limit B.analytic_center
  have hl : Tendsto g p.l (𝓝 D.y) := by
    have h := B.analytic_center.continuousAt.tendsto.comp A.limit
    rwa [B.value] at h
  let b := D.b + D.r * g
  have hb : K.mem b := K.add D.hb (K.mul D.hr hg)
  have he : ∀ᶠ x in p.l, D.z x - g x = (v x - b x) / D.r x := by
    filter_upwards [D.nz] with x hn
    simp only [Coordinate.z,b,Pi.add_apply,Pi.mul_apply]
    field_simp
    ring
  have hh := D.limit.sub hl
  rw [sub_self] at hh
  let C : Coordinate K v := ⟨b,D.r,hb,D.hr,D.nz,0,hh.congr' he⟩
  let c := fun x i => B.coeff i (A.β x)
  have hc : K.Maps c := K.maps_pi fun i => K.analytic A.bounded A.limit (B.analytic_coeff i)
  have hc' : Tendsto c p.l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h := (B.analytic_coeff i).continuousAt.tendsto.comp A.limit
    rw [B.lower] at h
    exact h
  let T : Kernel K 0 := ⟨A.E,A.β,A.q,A.bounded,A.limit,B.tail,B.analytic_tail⟩
  refine ⟨⟨C,rfl,c,hc,hc',fun i hi => .of_forall fun _ => congrFun (B.penultimate i hi) _,
    T,B.unit,?_⟩⟩
  have hl : Tendsto C.z p.l (𝓝 0) := C.limit
  filter_upwards [he,(A.limit.prodMk_nhds hl).eventually B.identity] with x hx h
  have he : g x + C.z x = D.z x := by
    change D.z x - g x = C.z x at hx
    rw [← hx]
    ring
  change A.F (A.β x,g x + C.z x) = _ at h
  rw [he] at h
  exact h

end Approx
end Speissegger.Subanalytic
