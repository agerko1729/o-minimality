module

public import PeriodCech.Coboundary

@[expose] public section

/-!
# The integrated total differential of a primitive
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN MeasureTheory Filter

variable {G : Diagram.Shape} {a k n N : ℕ} {B : Diagram.Bundle G (RealSpace a)}
  {F : Diagram.Coordinates B}

namespace Cohomologous

variable {t : RealSpace a} {ω η θ : Diagram.Forms F}
  {V : Set (RealSpace a)} (hf : F.Maps V N) (ht : t ∈ V)
  (h : Cohomologous t k ω η θ) {j : G.Node} (hn : n+G.level j = k)
  {σ : Simp ((B.fiber t).X j) n} (hσ : σ ∈ tame (F.place t j) n)

include hn hσ in
theorem check_atom (hw : 0 < k → θ.Smooth t k.pred) :
    (θ.cochain t).check n j (atom σ) =
    G.sign j * integrate ((F.place t j).comp σ) (θ.derivative t n j) +
      (θ.cochain t).incoming n j (atom σ) := by
  cases k with
  | zero =>
    have : n = 0 := by omega
    subst n
    rw [Diagram.System.Cochain.check,Diagram.Forms.derivative,Stokes.primitive,
      Stokes.integral_zero,mul_zero,zero_add]
  | succ k => exact θ.check_atom t n k j σ hn hσ (hw (by omega))

include hf ht hn hσ in
theorem check_integral (hw : 0 < k → θ.Smooth t k.pred) {u : RealSpace n → ℂ}
    (hu : IntegrableOn u (simplex n))
    (heq : ∀ᵐ x ∂(volume.restrict (simplex n)), u x = θ.pull t n j (sample σ) x) :
    (θ.cochain t).check n j (atom σ) = ∫ x in simplex n, u x := by
  let μ := volume.restrict (simplex n)
  let A := density ((F.place t j) ∘ sample σ) (θ.derivative t n j)
  let M := fun i e => density ((F.place t i) ∘ (B.map i j e t) ∘ sample σ) (θ.field t n i)
  have hi i e : Integrable (fun x => G.weight i j e * M i e x) μ := by
    have ho := G.order i j e
    have hp := hw (by omega)
    have hb : n+G.level i = k.pred := by rw [Nat.pred_eq_sub_one]; omega
    exact (density_integrable hb (hf.tame ht e hσ) hp).const_mul _
  have hs : Integrable (fun x => ∑ i, ∑ e, G.weight i j e * M i e x) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun e _ => hi i e))
  have he : ∫ x, G.sign j * A x ∂μ = ∫ x, u x - ∑ i, ∑ e, G.weight i j e * M i e x ∂μ := by
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    exact eq_sub_iff_add_eq.mpr hx.symm
  rw [integral_const_mul,integral_sub hu hs,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun e _ => hi i e))] at he
  have hv i : (∫ x, ∑ e, G.weight i j e * M i e x ∂μ) =
      ∑ e, G.weight i j e * ∫ x, M i e x ∂μ := by
    rw [integral_finsetSum _ (fun e _ => hi i e)]
    simp only [integral_const_mul]
  simp only [hv] at he
  rw [check_atom hn hσ hw,Diagram.Forms.incoming_atom]
  exact eq_sub_iff_add_eq.mp he

include hf ht h hn hσ in
theorem difference_atom :
    (ω.cochain t n j - η.cochain t n j) (atom σ) = (θ.cochain t).check n j (atom σ) := by
  have hE := density_integrable hn hσ h.first
  have hL := density_integrable hn hσ h.second
  rw [check_integral hf ht hn hσ h.primitive (hE.sub hL) (almost hf ht h hn hσ),LinearMap.sub_apply]
  simp only [Diagram.Forms.cochain,extend_atom,Pi.sub_apply]
  exact (integral_sub hE hL).symm

end Cohomologous
end SharpPeriods.Cech
