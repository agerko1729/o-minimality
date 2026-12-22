module

public import Speissegger.Subanalytic.Approx.Kernel
public import Speissegger.Prepare.Active

/-! # Normalize the limiting state germ before the order argument -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


theorem Kernel.normalize (D : Coordinate K v) (A : Kernel K D.y) :
    A.eval D.z =ᶠ[p.l] 0 ∨ ∃ (d : X → ℝ) (B : Kernel K D.y),
      K.mem d ∧ B.active ∧ ∀ᶠ x in p.l, A.eval D.z x = d x * B.eval D.z x := by
  let H := fun w : A.E.X × ℝ => A.F (w.1,D.y+w.2)
  have ha : AnalyticAt ℝ H (A.q,0) := A.analytic.comp_of_eq
    (analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)) (by simp)
  obtain ⟨T⟩ := Prepare.finiteTaylor ha
  let c := T.coeff ∘ A.β
  have hc : K.Maps c := K.maps_analytic A.bounded A.limit T.coeffAnalytic
  have ht : Tendsto (fun x => D.z x-D.y) p.l (𝓝 0) := by
    have h := D.limit.sub_const D.y
    rw [sub_self] at h
    exact h
  have he : ∀ᶠ x in p.l, A.eval D.z x = T.kernel ((A.β x,c x),D.z x-D.y) := by
    filter_upwards [(A.limit.prodMk_nhds ht).eventually T.identity] with x h
    simpa only [eval,H,c,Function.comp_apply,Prepare.FiniteTaylor.kernel,add_sub_cancel] using h
  rcases K.normalize (K.component hc) with hz | ⟨d,a,hd,hn,ht,hu⟩
  · left
    filter_upwards [he,hz] with x hx hz
    simp [hx,hz,Prepare.FiniteTaylor.kernel]
  let u := fun x i => c x i / d x
  have hm : K.Maps u := K.maps_pi fun i => K.div (K.component hc i) hd
  let B : Kernel K D.y :=
    { E := pack T.Param
      β := fun t => (A.β t,u t)
      q := (A.q,a)
      bounded := K.maps_pair A.bounded hm
      limit := A.limit.prodMk_nhds ht
      F := fun w => T.kernel (w.1,w.2-D.y)
      analytic := (T.kernel_analytic a).comp_of_eq
        (analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const)) (by simp) }
  right
  refine ⟨d,B,hd,?_,?_⟩
  · intro h
    apply T.kernel_order a hu
    have hl : Tendsto (fun t : ℝ => D.y+t) (𝓝 0) (𝓝 D.y) := by
      simpa using ((tendsto_const_nhds (x := D.y)).add (tendsto_id (α := ℝ) (x := 𝓝 0)))
    filter_upwards [hl.eventually h] with t hh
    simpa [frozen,B] using hh
  filter_upwards [he,hn] with x hx hn
  have hh : c x = d x • u x := funext fun _ => (mul_div_cancel₀ _ hn).symm
  rw [hx,hh,T.kernel_smul]
  rfl

end Approx
end Speissegger.Subanalytic
