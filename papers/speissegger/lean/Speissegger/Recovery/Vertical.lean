module

public import Speissegger.Recovery.Multiplicity

@[expose] public section

/-! # Vertical derivatives and invariant lines for analytic phase fibres -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} {L : Set Atom} {V : A × Plane → Plane}

def jet (V : A × Plane → Plane) : ℕ → A × Plane → ℝ
  | 0 => fun w => (V w).1
  | n+1 => fun w => fderiv ℝ (fun z => jet V n (w.1,z)) w.2 (0,1)

theorem analytic_jet (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ)
    (n : ℕ) (a : A) (z : Plane) : AnalyticAt ℝ (fun z => jet V n (a,z)) z := by
  induction n with
  | zero => exact analyticAt_fst.comp (ha a z (mem_univ _))
  | succ n ih => exact analytic_bilin (ContinuousLinearMap.id ℝ _) ih.fderiv analyticAt_const

theorem iterated_jet (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ)
    (a : A) (x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun y => (V (a,x,y)).1) = (fun y => jet V n (a,x,y)) := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext y
    exact ((analytic_jet ha n a (x,y)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)) rfl).deriv

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem jet_definable (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ)
    (hv : DefMap L univ V) (n : ℕ) : DefMap L univ (jet V n) := by
  induction n with
  | zero => exact hv.fst
  | succ n ih =>
    let p := DefMap.var (T := L) (X := A × Plane)
    exact directional_definable ih p.fst p.snd (DefMap.const ((0,1):Plane))
      (fun w => (analytic_jet ha n _ _).differentiableAt)

theorem vertical_dichotomy (hb : Returns.PlanarBound L)
    (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hv : DefMap L univ V) :
    ∃ d : ℕ, ∀ (a : A) (z : Plane), (V (a,z)).1 = 0 →
      (∀ y, (V (a,z.1,y)).1 = 0) ∨
        ∃ i : Fin d, jet V i.val (a,z) = 0 ∧ jet V (i.val+1) (a,z) ≠ 0 := by
  let F := fun w : (A × Plane) × ℝ => (V (w.1.1,w.1.2.1,w.2)).1
  let q := DefMap.var (T := L) (X := (A × Plane) × ℝ)
  let p := DefMap.var (T := L) (X := A × Plane)
  have hF : DefMap L univ F := (q.fst.fst.pair (q.fst.snd.fst.pair q.snd)).map hv.fst
  have hana (a : A) (x y : ℝ) : AnalyticAt ℝ (fun t => (V (a,x,t)).1) y :=
    (analytic_jet ha 0 a (x,y)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨d,hd⟩ := uniform_order hb hF p.snd.snd (fun w => hana w.1 w.2.1 w.2.2)
  refine ⟨d,?_⟩
  rintro a ⟨x,y⟩ hz
  let f := fun t => (V (a,x,t)).1
  by_cases ht : analyticOrderAt f y = ⊤
  · have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero y (hana a x)).mp ht
    exact .inl (fun u => congrFun he u)
  let n := analyticOrderNatAt f y
  have hn : analyticOrderAt f y = n := (Nat.cast_analyticOrderNatAt ht).symm
  have hnd : n ≤ d := hd (a,x,y) n hn
  obtain ⟨hzero,hne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hana a x y)).mp hn
  rw [iterated_jet ha] at hne
  have hp : 0 < n := by
    by_contra hh
    rw [show n=0 by omega] at hne
    exact hne hz
  have hk := hzero (n-1) (by omega)
  rw [iterated_jet ha] at hk
  right
  refine ⟨⟨n-1,by omega⟩,hk,?_⟩
  simpa only [Nat.sub_add_cancel hp] using hne

end Speissegger.Recovery
