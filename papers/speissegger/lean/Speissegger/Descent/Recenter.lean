module

public import Speissegger.Descent.Equation

/-! # Account for the velocity of the moving analytic centre -/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior Hilbert16.Interior.Scene
open Speissegger.Prepare Speissegger.Terminal
namespace Speissegger.Descent

variable {S : Scalar.System} {U : Generic S.Index} {k : ℕ}


variable (T : Equation S U)

theorem Equation.recenter (ho : T.HasOrder k) (hk : 2 ≤ k) :
    Simple S U ∨ Nonempty (Reduced T k) := by
  rcases T.gain.either with hz | hn
  · exact .inl (T.stationary hz)
  have : CompleteSpace T.A.E.X := FiniteDimensional.complete ℝ _
  let B := (ho.depress T.A.analytic (by omega)).some
  let h := B.center ∘ T.A.β
  have hh : Bounded U h T.y := by
    have hu := T.A.bounded.comp B.analytic_center
    rwa [B.value] at hu
  let D := T.D.shift hh.factor
  have he : ∀ᶠ x in U.tested, h (project x) + D.z x = T.D.z x :=
    (T.D.shift_z hh.factor).mono fun _ hx => by rw [hx]; ring
  have hl := T.limit.sub (hh.tendsto.comp U.from_base)
  rw [sub_self] at hl
  have hD : Tendsto D.z U.tested (𝓝 0) := hl.congr' ((T.D.shift_z hh.factor).mono fun _ hx => hx.symm)
  let q := dx h / T.G
  have hq : Factor U q := hh.derivative.div T.gain
  have hs : ∀ᶠ x in U.tested, speed D.z x (S.V x.1 x.2) =
      T.G (project x) * (T.A.eval T.D.z x - q (project x)) * (S.V x.1 x.2).1 := by
    filter_upwards [T.D.shift_speed hh.factor, T.identity, U.from_base.eventually hn] with x hv hx hn
    rw [hv, hx, mul_sub, show T.G (project x) * q (project x) = dx h (project x)
      from mul_div_cancel₀ _ hn]
    ring
  rcases small_or_inverse hq with hsmall | ⟨hnq,l,hi⟩
  · right
    let i₀ : Fin k := ⟨0,by omega⟩
    let c := fun t i => B.coeff i (T.A.β t) - if i = i₀ then q t else 0
    have hc : Bounded U c 0 := by
      apply Bounded.pi
      intro i
      have hi := T.A.bounded.comp (B.analytic_coeff i)
      rw [B.lower] at hi
      by_cases hj : i = i₀
      · have hh := hi.sub hsmall
        rw [sub_self] at hh
        exact hh.congr (.of_forall fun t => by simp [c,hj])
      simpa only [c,ite_eq_right hj,sub_zero,Pi.zero_apply,Function.comp_def] using hi
    have hpen (i : Fin k) (hj : i.val+1=k) : ∀ᶠ t in U.base, c t i = 0 := by
      have hne : i ≠ i₀ := by intro e; rw [e] at hj; change 0+1=k at hj; omega
      exact .of_forall fun t => by simp [c,hne,B.penultimate i hj]
    let A : Kernel U 0 := ⟨T.A.E,T.A.β,T.A.p,T.A.bounded,B.tail,B.analytic_tail⟩
    refine ⟨⟨D,hD,c,hc,hpen,A,B.unit,hn,?_⟩⟩
    filter_upwards [hs,he,(A.inputs hD).eventually B.identity] with x hx he hi
    change T.A.F (T.A.β (project x),h (project x)+D.z x) =
      (∑ i, B.coeff i (T.A.β (project x)) * D.z x^i.val) + D.z x^k * A.eval D.z x at hi
    rw [he] at hi
    change T.A.eval T.D.z x = _ at hi
    have hh : (∑ i, c (project x) i * D.z x^i.val) =
        (∑ i, B.coeff i (T.A.β (project x)) * D.z x^i.val) - q (project x) := by
      simp [c,sub_mul,Finset.sum_sub_distrib,ite_mul,i₀]
    rw [hx,hi,hh]
    ring
  left
  let J := (Kernel.base hh 0).add (Kernel.coordinate U 0)
  have hJ : J.value = T.y := add_zero T.y
  let A := ((Kernel.base hi 0).mul (T.A.compose J hJ)).sub (Kernel.base (Bounded.const U (1:ℝ)) 0)
  have hv : T.A.value = 0 := by
    have he := ho.lower 0 (by omega)
    rw [jet_zero] at he
    exact he
  have hA : A.value ≠ 0 := by
    change l * T.A.frozen (T.y + 0) - 1 ≠ 0
    rw [add_zero, show T.A.frozen T.y = 0 from hv]
    simp
  refine ⟨⟨D,0,A,T.G*q,T.gain.mul hq,T.old,hD,?_⟩, .inl hA⟩
  filter_upwards [hs,he,U.from_base.eventually hnq] with x hx he hn
  have hr : A.eval D.z x = (q (project x))⁻¹ * T.A.eval T.D.z x - 1 := by
    change (q (project x))⁻¹ * T.A.F (T.A.β (project x),h (project x) + D.z x) - 1 = _
    rw [he]
    rfl
  rw [hx, hr, Pi.mul_apply]
  field_simp

end Speissegger.Descent
