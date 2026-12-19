module

public import PeriodDescent.Inverse

@[expose] public section

/-!
# Étale coordinate windows centered at an arbitrary point
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN AlgebraicChart Descent Horizontal Matrix Exponential

open scoped Topology
variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

def input (x : Space (n+a)) := A.u x - A.u D.center
def back (z : Space n) := unscale D (z + A.u D.center)
def zone := {z | z + A.u D.center ∈ neighborhood D}

theorem zone_open : IsOpen (zone D) :=
  (neighborhood_open D).preimage (continuous_id.add continuous_const)

theorem zone_zero : 0 ∈ zone D := by
  simpa only [zone,mem_ofPred_eq,zero_add] using neighborhood_mem D

theorem input_center : input D D.center = 0 := sub_self _

theorem input_analytic (x : Space (n+a)) : AnalyticAt ℂ (input D) x :=
  by
    have h : AnalyticAt ℂ A.u x := analyticAt_pi_iff.mpr fun i : Fin n =>
      (analyticAt_pi_iff.mp (evaluate_analytic A.eqs x)) (i.castAdd a)
    exact h.sub analyticAt_const

theorem back_analytic {z : Space n} (hz : z ∈ zone D) : AnalyticAt ℂ (back D) z :=
  (unscale_analytic D hz).comp (f := fun y => y + A.u D.center) (analyticAt_id.add analyticAt_const)

theorem back_into {z : Space n} (hz : z ∈ zone D) : back D z ∈ A.part :=
  unscale_into D hz

theorem back_input {x : Space (n+a)} (hx : x ∈ A.part) (hi : x ∈ D.inner) :
    back D (input D x) = x := by
  rw [back,input,sub_add_cancel,unscale_left D hx hi]

theorem input_back {z : Space n} (hz : z ∈ zone D) : input D (back D z) = z := by
  rw [input,back,unscale_right D hz,add_sub_cancel_right]

theorem back_zero (hx : D.center ∈ A.part) : back D 0 = D.center := by
  rw [← input_center D,back_input D hx D.center_inner]

theorem back_direction {z : Space n} (hz : z ∈ zone D) (i : Fin n) :
    fderiv ℂ (back D) z (Pi.single i 1) = A.tangent i (back D z) := by
  have hd := (unscale_analytic D hz).differentiableAt.hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℂ) z).add_const (A.u D.center))
  change HasFDerivAt (back D) _ z at hd
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
  exact unscale_direction D hz i

theorem input_direction {z : Space n} (hz : z ∈ zone D) (i : Fin n) :
    fderiv ℂ (input D) (back D z) (A.tangent i (back D z)) = Pi.single i 1 := by
  have he : input D ∘ back D =ᶠ[𝓝 z] id :=
    ((zone_open D).eventually_mem hz).mono fun _ hy => input_back D hy
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℂ)) (Pi.single i 1)
  rw [fderiv_comp z (input_analytic D _).differentiableAt (back_analytic D hz).differentiableAt,
    ContinuousLinearMap.comp_apply,back_direction D hz,fderiv_id,ContinuousLinearMap.id_apply] at h
  exact h

end SharpPeriods.Etale
