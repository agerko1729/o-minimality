module

public import Speissegger.Prepare.Mixed

@[expose] public section

/-! # The leading term when every lower term is negligible -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare.Mixed

variable {α : Type} {U : Generic α} {k : ℕ} {c : Line α → Fin k → ℝ}
  {w : Point α → ℝ} (A : Kernel U 0) (hc : Bounded U c 0)
  (hw : Tendsto w U.tested (𝓝 0))
  (hs : ∀ i, Tendsto (fun x => c (project x) i / w x ^ (k-i.val)) U.tested (𝓝 0))

def leading : Mixed U w where
  E := A.E
  β := A.β
  p := A.p
  bounded := A.bounded
  I := Option (Fin k)
  c i := i.elim (fun _ => 1) (fun j t => c t j)
  hc := by
    rintro (_ | i)
    · exact Factor.const U 1
    exact (hc.component i).factor
  n i := i.elim 1 (fun j => -((k-j.val:ℕ):ℤ))
  small := by
    rintro (_ | i)
    · simpa using hw
    change Tendsto (fun x => c (project x) i * w x ^ (-((k-i.val:ℕ):ℤ))) U.tested (𝓝 0)
    simpa only [zpow_neg,zpow_natCast,div_eq_mul_inv] using hs i
  F := fun x => (∑ i, x.2 (some i)) + A.F (x.1,x.2 none)
  analytic := by
    let p : A.E.X × (Option (Fin k) → ℝ) := (A.p,0)
    have hi (i) : AnalyticAt ℝ (fun x : A.E.X × (Option (Fin k) → ℝ) => x.2 i) p :=
      analyticAt_pi_iff.mp analyticAt_snd i
    exact (Finset.univ.analyticAt_fun_sum fun i _ => hi (some i)).add
      (A.analytic.comp_of_eq (analyticAt_fst.prod (hi none)) rfl)

theorem leading_value : (leading A hc hw hs).value = A.value := by
  change (∑ _ : Fin k, (0:ℝ)) + A.value = A.value
  simp

theorem leading_eval (hn : ∀ᶠ x in U.tested, w x ≠ 0) :
    ∀ᶠ x in U.tested,
      (∑ i, c (project x) i * w x ^ i.val) + w x ^ k * A.eval w x =
      w x ^ k * (leading A hc hw hs).eval x := by
  filter_upwards [hn] with x hx
  have hk (i : Fin k) : w x ^ k = w x ^ (k-i.val) * w x ^ i.val := by
    rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
  have he (i : Fin k) : w x ^ k * (c (project x) i * (w x ^ (k-i.val))⁻¹) =
      c (project x) i * w x ^ i.val := by
    rw [hk i]
    field_simp
  change _ = w x ^ k * ((∑ i, c (project x) i * w x ^ (-((k-i.val:ℕ):ℤ))) +
    A.F (A.β (project x),1 * w x ^ (1:ℤ)))
  simp only [zpow_neg,zpow_natCast,zpow_one,one_mul,Kernel.eval,mul_add,Finset.mul_sum,he]

end Speissegger.Prepare.Mixed
