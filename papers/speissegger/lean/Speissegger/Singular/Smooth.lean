module

public import Speissegger.Singular.Basic
public import Speissegger.Singular.Tie
public import Speissegger.Prepare.Comparable

@[expose] public section

/-! # The slope is a regular analytic family on a comparable scale -/

noncomputable section
open Filter Set Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare Terminal

variable {α : Type} {U : Generic α} {P Q : Point α → ℝ}

theorem Annulus.smooth (A : Annulus U P Q) (h : OnScale U A.D.z) : SmoothSlope U P Q := by
  obtain ⟨r,l,hr,hn,hl,ht⟩ := h
  let D := A.D.scale hr.factor hn
  have hs := scale_back A.D hr.factor hn
  have hd : Tendsto D.z U.tested (𝓝 l) :=
    ht.congr' ((A.D.scale_z hr.factor hn).mono fun _ h => h.symm)
  let M := A.A.scale hr.factor hs
  obtain ⟨B,hv,he⟩ := M.kernelize hd hl
  let F : Kernel U l :=
    ⟨B.E,B.β,B.p,B.bounded,fun w => w.2 ^ A.k * B.F w,(analyticAt_snd.pow _).mul B.analytic⟩
  have hf : F.value ≠ 0 := by
    change l ^ A.k * B.value ≠ 0
    rw [hv]
    exact mul_ne_zero (pow_ne_zero _ hl) A.active
  have hq := A.vertical.scale hr hs l
  refine ⟨D,l,hd,hq.quotient (A.factor.mul (hr.factor.pow A.k)) F hf ?_⟩
  have hm : A.A.eval =ᶠ[U.tested] B.eval D.z :=
    (A.A.scale_eval hr.factor hs).trans (.of_forall fun _ => congrFun he _)
  filter_upwards [A.present,hs,hm] with x e k v
  change P x = A.g (project x) * r (project x) ^ A.k * (D.z x ^ A.k * B.eval D.z x)
  rw [e,k,v,mul_pow]
  ring

end Speissegger.Singular
