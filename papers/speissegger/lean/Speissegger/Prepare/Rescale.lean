module

public import Speissegger.Prepare.Scale
public import Speissegger.Prepare.Kernel

@[expose] public section

/-! # An analytic rescaling with a prescribed polynomial limit -/

noncomputable section
open Filter Set Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare.Scale

variable {α : Type} {U : Generic α} {k : ℕ} {c : Line α → Fin k → ℝ}
  {w : Point α → ℝ} (S : Speissegger.Prepare.Scale U c w) (A : Kernel U 0)

def kernel : Kernel U S.y where
  E := pack ((A.E.X × ℝ) × (Fin k → ℝ))
  β := fun t => ((A.β t,S.r t),fun i => c t i / S.r t ^ (k-i.val))
  p := ((A.p,0),S.d)
  bounded := (A.bounded.pair S.small).pair S.normalized
  F := fun p => (∑ i, p.1.2 i * p.2 ^ i.val) + p.2 ^ k * A.F (p.1.1.1,p.1.1.2 * p.2)
  analytic := by
    let X := ((A.E.X × ℝ) × (Fin k → ℝ)) × ℝ
    let y : X := (((A.p,0),S.d),S.y)
    have hd : AnalyticAt ℝ (fun p : X => p.1.2) y := analyticAt_snd.comp analyticAt_fst
    have h : AnalyticAt ℝ (fun p : X => p.1.1) y := analyticAt_fst.comp analyticAt_fst
    have hg : AnalyticAt ℝ (fun p : X => (p.1.1.1,p.1.1.2 * p.2)) y :=
      (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).mul analyticAt_snd)
    have ha := A.analytic.comp_of_eq hg (by simp [y])
    have hh : AnalyticAt ℝ (fun p : X => ∑ i, p.1.2 i * p.2 ^ i.val) y :=
      Finset.univ.analyticAt_fun_sum fun i _ =>
        (analyticAt_pi_iff.mp hd i).mul (analyticAt_snd.pow _)
    have hz : AnalyticAt ℝ (fun p : X => p.2 ^ k) y := analyticAt_snd.pow k
    have hall := hh.add (hz.mul ha)
    exact hall

theorem frozen (v : ℝ) :
    (S.kernel A).frozen v = (∑ i, S.d i * v ^ i.val) + v ^ k * A.value := by
  simp [Kernel.frozen,Kernel.value,kernel]

theorem identity {z : Point α → ℝ} (he : ∀ᶠ x in U.tested, w x = S.r (project x) * z x) :
    ∀ᶠ x in U.tested,
      (∑ i, c (project x) i * w x ^ i.val) + w x ^ k * A.eval w x =
      S.r (project x) ^ k * (S.kernel A).eval z x := by
  filter_upwards [he,U.from_base.eventually S.nz] with x hx hn
  let s := S.r (project x)
  change s ≠ 0 at hn
  change w x = s * z x at hx
  have hd (i : Fin k) : c (project x) i * w x ^ i.val =
      s ^ k * (c (project x) i / s ^ (k-i.val) * z x ^ i.val) := by
    have hk : s ^ k = s ^ (k-i.val) * s ^ i.val := by
      rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
    rw [hx,mul_pow,hk]
    field_simp
  have hh : (∑ i, c (project x) i * w x ^ i.val) =
      s ^ k * ∑ i, c (project x) i / s ^ (k-i.val) * z x ^ i.val := by
    simp only [hd,Finset.mul_sum]
  change _ = s ^ k * ((∑ i, c (project x) i / s ^ (k-i.val) * z x ^ i.val) +
    z x ^ k * A.F (A.β (project x), s * z x))
  rw [mul_add, ← hh, ← hx]
  change _ = _ + s ^ k * (z x ^ k * A.eval w x)
  rw [hx, mul_pow, mul_assoc]

end Speissegger.Prepare.Scale
