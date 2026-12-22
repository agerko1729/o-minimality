module

public import Speissegger.Singular.Terms
public import Speissegger.Singular.Basic

@[expose] public section

/-!
# Recovering an analytic unit at a dominant Taylor coefficient

The finite Taylor representation controls the analytic remainder
by the same finitely many coefficients, even at singular parameters.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare

variable {α : Type} {U : Generic α} {w : Point α → ℝ}
    (A : Kernel U 0) (T : FiniteTaylor A.p A.F) (j : Fin T.n)
    (h : Dominant (T.coeff ∘ A.β) w U j) (hw : Tendsto w U.tested (𝓝 0))
    (hn : ∀ᶠ x in U.tested, w x ≠ 0)

def residual : Mixed U w where
  E := A.E
  β := A.β
  p := A.p
  bounded := A.bounded
  I := Option (Fin T.n)
  c i := i.elim (fun _ => 1) (fun i t =>
    if i = j then 0 else T.coeff (A.β t) i / T.coeff (A.β t) j)
  hc := by
    rintro (_ | i)
    · exact Factor.const _ _
    have hc := A.bounded.comp T.coeffAnalytic
    by_cases hi : i = j
    · simpa [hi] using Factor.const U 0
    have hf : Factor U (fun t => T.coeff (A.β t) i / T.coeff (A.β t) j) :=
      (hc.component i).factor.div (hc.component j).factor
    simpa [hi] using hf
  n i := i.elim 1 (fun i => (i.val:ℤ)-(j.val:ℤ))
  small := by
    rintro (_ | i)
    · simpa using hw
    by_cases hi : i = j
    · simp [hi]
      exact tendsto_const_nhds
    refine (h.small i hi).congr' ?_
    filter_upwards [hn] with x hx
    simpa [hi] using term_ratio (a := T.coeff ∘ A.β) i j x hx
  F := fun x => ∑ i : Fin T.n, (if i=j then 1 else x.2 (some i)) *
    (1+x.2 none ^ (T.n-i.val) * T.tail i (x.1,x.2 none))
  analytic := by
    let X := A.E.X × (Option (Fin T.n) → ℝ)
    let p : X := (A.p,0)
    have ha (i) : AnalyticAt ℝ (fun x : X => x.2 i) p :=
      analyticAt_pi_iff.mp analyticAt_snd i
    refine Finset.univ.analyticAt_fun_sum fun i _ => ?_
    have hr : AnalyticAt ℝ (fun x : X => if i=j then 1 else x.2 (some i)) p := by
      split_ifs
      · exact analyticAt_const
      · exact ha (some i)
    exact hr.mul (analyticAt_const.add (((ha none).pow _).mul
      ((T.analytic i).comp_of_eq (analyticAt_fst.prod (ha none)) rfl)))

theorem residual_value : (residual A T j h hw hn).value = 1 := by
  change (∑ i : Fin T.n, (if i=j then 1 else (0:ℝ)) *
    (1 + 0 ^ (T.n-i.val) * T.tail i (A.p,0))) = 1
  have hk (i : Fin T.n) : T.n-i.val ≠ 0 := (Nat.sub_pos_of_lt i.isLt).ne'
  simp [hk]

theorem residual_eval :
    ∀ᶠ x in U.tested, A.eval w x =
      term (T.coeff ∘ A.β) w j x * (residual A T j h hw hn).eval x := by
  let M := residual A T j h hw hn
  let c := T.coeff ∘ A.β
  filter_upwards [(A.inputs hw).eventually T.identity,hn,U.from_base.eventually h.nz] with x he hx hd
  have h₁ : M.profile x none = w x := by simp [M,Mixed.profile,residual]
  have h₂ (i : Fin T.n) : term c w j x * (if i = j then 1 else M.profile x (some i)) =
      term c w i x := by
    by_cases hi : i = j
    · simp [hi]
    have hh : M.profile x (some i) = term c w i x / term c w j x := by
      rw [term_ratio _ _ _ hx]
      simp [M,Mixed.profile,residual,hi,c]
    rw [ite_eq_right hi,hh,mul_div_cancel₀ _ (show term c w j x ≠ 0 from mul_ne_zero hd (pow_ne_zero _ hx))]
  change A.F (A.β (project x),w x) = term c w j x *
    ∑ i : Fin T.n, (if i=j then 1 else M.profile x (some i)) *
      (1+M.profile x none ^ (T.n-i.val) * T.tail i (A.β (project x),M.profile x none))
  rw [he,h₁,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : w x ^ T.n = w x ^ i.val * w x ^ (T.n-i.val) := by
    rw [← pow_add,Nat.add_sub_of_le i.isLt.le]
  rw [← mul_assoc,h₂]
  simp only [term,c,Function.comp_apply,hh]
  ring

end Speissegger.Singular
