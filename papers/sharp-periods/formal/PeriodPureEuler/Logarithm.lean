module

public import PeriodPureEuler.Contraction
public import PeriodPureEuler.Ambient

@[expose] public section

/-! # Splitting by logarithmic differentiation of a nonvanishing coordinate. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists
variable {ι : Type} (S : Face ι)

variable (j : ι) (hj : j∈S.val)

def logarithm (n : ℕ) : A S n →ₗ[D S] A S (n+1) :=
  Z S j hj • wedge ℂ (X S j) n

theorem log_at (n : ℕ) (x : A S n) : logarithm S j hj n x = Z S j hj • wedge ℂ (X S j) n x := rfl

theorem right (n : ℕ) (x : R S n) :
    contract S (n+1) (logarithm S j hj n (inc S n x)) = inc S n x := by
  rw [log_at,(contract S _).map_smul,interior,rate_at,horizontal,map_zero,sub_zero,
    smul_smul,cancel,one_smul]

theorem log_log (n : ℕ) (x : A S n) :
    logarithm S j hj (n+1) (logarithm S j hj n x) = 0 := by
  rw [log_at,log_at,(wedge ℂ _ _).map_smul,basic_square,smul_zero,smul_zero]

theorem move (n : ℕ) (b : D S) (x : A S n) :
    wedge ℂ b (n+1) (logarithm S j hj n x) = -logarithm S j hj (n+1) (wedge ℂ b n x) := by
  rw [log_at,log_at,(wedge ℂ _ _).map_smul,←smul_neg,eq_neg_of_add_eq_zero_left (basic_pair b _ x)]

theorem distribution (n : ℕ) (i : ι) (x : A S n) :
    Z S j hj • wedge ℂ (X S i) n x =
      (r S j hj i).val • logarithm S j hj n x + wedge ℂ (r S j hj i).val n x := by
  have e : (r S j hj i).val * X S j = X S i := Proj.clear (q ι) S i j hj
  rw [←e,wedge_mul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_add,
    smul_comm (Z S j hj),smul_smul (Z S j hj),cancel,one_smul,log_at]

theorem vanish [Fintype ι] (n : ℕ) (h : Fintype.card ι ≤ n) : Subsingleton (R S n) := by
  obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr S.prop
  have t := beyond S (n:=n+1) (by omega)
  exact ⟨fun x y => faithful S n ((right S k hk n x).symm.trans
    ((congrArg (contract S (n+1)) (t.elim _ _)).trans (right S k hk n y)))⟩

variable [LinearOrder ι] [Fintype ι] {n : ℕ}

theorem log_mem {x : A S n} (hx : x∈ambient S n) : logarithm S j hj n x∈ambient S (n+1) :=
  prepend S j (inverse S j hj) hx

theorem deriv_mem {x : A S n} (hx : x∈ambient S n) (b : U S) :
    wedge ℂ b.val n x∈ambient S (n+1) := by
  refine Proj.induction ℂ (q ι) S (P:=fun u => wedge ℂ u.val n x∈ambient S (n+1))
    (fun i k hk => ?_) (fun a => ?_) (fun _ _ h g => ?_) (fun a c h g => ?_) b
  · have t := distribution S k hk n i x
    rw [show (Proj.frac ℂ (q ι) S i k hk).val = (r S k hk i).val from rfl,
      ←sub_eq_of_eq_add' t]
    exact Submodule.sub_mem _ (prepend S i (inverse S k hk) hx)
      (stable S (r S k hk i).prop (log_mem S k hk hx))
  · change wedge ℂ (algebraMap ℂ (D S) a) n x ∈ _
    rw [wedge_base,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · rw [Subalgebra.coe_add,wedge_add,LinearMap.add_apply]
    exact Submodule.add_mem _ h g
  rw [Subalgebra.coe_mul,wedge_mul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  exact Submodule.add_mem _ (stable S a.prop g) (stable S c.prop h)

theorem chart_mem (x : R S n) : inc S n x∈ambient S n := by
  induction n with
  | zero =>
    rw [PureCurve.represent ℂ (U S) x,scale,at_inc,pull_symbol]
    rw [show (U S).val ∘ Fin.elim0 = X S ∘ Fin.elim0 from Subsingleton.elim _ _]
    exact term S _ ((chart S _).mpr (PureCurve.functions ℂ (U S) x).prop)
  | succ n ih =>
    induction x using Homotopy.induction with
    | h a v =>
      rw [scale,←Fin.cons_self_tail v,←wedge_apply,push]
      exact stable S a.prop (deriv_mem S (ih _) _)
    | hadd x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
end SharpPeriods.PureEuler
