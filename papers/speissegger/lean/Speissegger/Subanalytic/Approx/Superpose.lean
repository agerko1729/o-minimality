module

public import Speissegger.Subanalytic.Approx.Common

/-!
# Bounded superposition in a common coordinate

The outside multiplier has a finite limit whenever the presented
function does. It can then be included among the bounded features,
so that analytic superposition requires just one new kernel.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


theorem Shared.absorb {D : Coordinate K v} (H : Shared D f) {a : ℝ}
    (ha : Tendsto f p.l (𝓝 a)) :
    ∃ B : Kernel K D.y, B.value = a ∧ f =ᶠ[p.l] B.eval D.z := by
  have hl := H.A.tendsto D.limit
  have ht : Tendsto H.G p.l (𝓝 (a / H.A.value)) := by
    refine (ha.div hl H.unit).congr' ?_
    filter_upwards [H.identity, hl.eventually_ne H.unit] with x hx hn
    change f x / H.A.eval D.z x = H.G x
    change H.A.eval D.z x ≠ 0 at hn
    rw [hx,mul_div_cancel_right₀ _ hn]
  let B := (Kernel.base K D.y H.gain ht).mul H.A
  exact ⟨B,div_mul_cancel₀ a H.unit,H.identity⟩

variable {ι : Type} [Fintype ι] {y : ℝ}

def Kernel.superpose (A : ι → Kernel K y) {F : (ι → ℝ) → ℝ}
    (ha : AnalyticAt ℝ F (fun i => (A i).value)) : Kernel K y where
  E := pack ((i : ι) → (A i).E.X)
  β := fun x i => (A i).β x
  q := fun i => (A i).q
  bounded := K.maps_product (fun i => (A i).bounded)
  limit := tendsto_pi_nhds.mpr (fun i => (A i).limit)
  F := fun w => F (fun i => (A i).F (w.1 i,w.2))
  analytic := by
    let Y := ((i : ι) → (A i).E.X) × ℝ
    let u : Y := (fun i => (A i).q,y)
    have hh (i) : AnalyticAt ℝ (fun p : Y => (p.1 i,p.2)) u :=
      (analyticAt_pi_iff.mp analyticAt_fst i).prod analyticAt_snd
    exact ha.comp_of_eq (AnalyticAt.pi fun i => (A i).analytic.comp_of_eq (hh i) rfl) rfl

theorem superpose (h : Approximable K v) {f : X → ι → ℝ} {a : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : ∀ i, Represented K v (fun x => f x i)) (ha : Tendsto f p.l (𝓝 a))
    (hF : AnalyticAt ℝ F a) :
    ∃ (D : Coordinate K v) (A : Kernel K D.y), F ∘ f =ᶠ[p.l] A.eval D.z := by
  obtain ⟨D,H⟩ := common h hf
  have hu (i) := (H i).some.absorb (tendsto_pi_nhds.mp ha i)
  choose B he hv using hu
  have hEq : (fun i => (B i).value) = a := funext he
  refine ⟨D,Kernel.superpose B (hEq.symm ▸ hF),?_⟩
  filter_upwards [eventually_all.mpr hv] with x hx
  exact congrArg F (funext hx)

end Approx
end Speissegger.Subanalytic
