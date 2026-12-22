module

public import Speissegger.Subanalytic.Approx.Recenter
public import Speissegger.Subanalytic.Approx.Balance
public import Speissegger.Descent.Polynomial

/-! # A rescaled analytic kernel with a depressed polynomial limit -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


namespace Balance
variable {k : ℕ} {D : Coordinate K v} {c : X → Fin k → ℝ}
  (P : Balance D c) (A : Kernel K 0) (hc : K.Maps c)

def kernel : Kernel K P.C.y where
  E := pack ((A.E.X × ℝ) × (Fin k → ℝ))
  β := fun t => ((A.β t,P.r t),fun i => c t i / P.r t ^ (k-i.val))
  q := ((A.q,0),P.d)
  bounded := K.maps_pair (K.maps_pair A.bounded (K.maps_real P.hr))
    (K.maps_pi fun i => K.div (K.component hc i) (K.pow P.hr _))
  limit := (A.limit.prodMk_nhds P.limit).prodMk_nhds P.normalized
  F := fun p => (∑ i, p.1.2 i * p.2 ^ i.val) + p.2 ^ k * A.F (p.1.1.1,p.1.1.2 * p.2)
  analytic := by
    let Y := ((A.E.X × ℝ) × (Fin k → ℝ)) × ℝ
    let y : Y := (((A.q,0),P.d),P.C.y)
    have hd : AnalyticAt ℝ (fun p : Y => p.1.2) y := analyticAt_snd.comp analyticAt_fst
    have h : AnalyticAt ℝ (fun p : Y => p.1.1) y := analyticAt_fst.comp analyticAt_fst
    have hg : AnalyticAt ℝ (fun p : Y => (p.1.1.1,p.1.1.2 * p.2)) y :=
      (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).mul analyticAt_snd)
    have ha := A.analytic.comp_of_eq hg (by simp [y])
    have hh : AnalyticAt ℝ (fun p : Y => ∑ i, p.1.2 i * p.2 ^ i.val) y :=
      Finset.univ.analyticAt_fun_sum fun i _ =>
        (analyticAt_pi_iff.mp hd i).mul (analyticAt_snd.pow _)
    have hz : AnalyticAt ℝ (fun p : Y => p.2 ^ k) y := analyticAt_snd.pow k
    exact hh.add (hz.mul ha)

theorem frozen : (P.kernel A hc).frozen = Descent.poly P.d A.value := by
  funext z
  simp [Kernel.frozen,Kernel.value,kernel,Descent.poly]

theorem expansion :
    ∀ᶠ x in p.l, (∑ i, c x i * D.z x ^ i.val) + D.z x ^ k * A.eval D.z x =
      P.r x ^ k * (P.kernel A hc).eval P.C.z x := by
  filter_upwards [P.identity,P.nz] with x hx hn
  let s := P.r x
  change s ≠ 0 at hn
  change D.z x = s * P.C.z x at hx
  have hd (i : Fin k) : c x i * D.z x ^ i.val =
      s ^ k * (c x i / s ^ (k-i.val) * P.C.z x ^ i.val) := by
    have hk : s ^ k = s ^ (k-i.val) * s ^ i.val := by
      rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
    rw [hx,mul_pow,hk]
    field_simp
  have hh : (∑ i, c x i * D.z x ^ i.val) =
      s ^ k * ∑ i, c x i / s ^ (k-i.val) * P.C.z x ^ i.val := by
    simp only [hd,Finset.mul_sum]
  change _ = s ^ k * ((∑ i, c x i / s ^ (k-i.val) * P.C.z x ^ i.val) +
    P.C.z x ^ k * A.F (A.β x,s * P.C.z x))
  rw [mul_add,← hh,← hx]
  change _ = _ + s ^ k * (P.C.z x ^ k * A.eval D.z x)
  rw [hx,mul_pow,mul_assoc]

end Balance
end Approx
end Speissegger.Subanalytic
