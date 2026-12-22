module

public import Speissegger.Subanalytic.Approx.Common

/-! # Products, quotients, powers and signs of unit presentations -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


namespace Represented

theorem mul (h : Approximable K v) (hf : Represented K v f) (hg : Represented K v g) :
    Represented K v (f*g) := by
  obtain ⟨D,H,L⟩ := pair h hf hg
  let A := H.some
  let B := L.some
  refine ⟨⟨D,A.A.mul B.A,A.G*B.G,K.mul A.gain B.gain,mul_ne_zero A.unit B.unit,?_⟩⟩
  filter_upwards [A.identity,B.identity] with x hf hg
  change f x * g x = (A.G x * B.G x) * (A.A.eval D.z x * B.A.eval D.z x)
  rw [hf,hg]
  ring

theorem div (h : Approximable K v) (hf : Represented K v f) (hg : Represented K v g) :
    Represented K v (f/g) := by
  obtain ⟨D,H,L⟩ := pair h hf hg
  let A := H.some
  let B := L.some
  refine ⟨⟨D,A.A.div B.A B.unit,A.G/B.G,K.div A.gain B.gain,div_ne_zero A.unit B.unit,?_⟩⟩
  filter_upwards [A.identity,B.identity] with x hf hg
  change f x / g x = (A.G x / B.G x) * (A.A.eval D.z x / B.A.eval D.z x)
  rw [hf,hg]
  exact mul_div_mul_comm ..

theorem power (hf : Represented K v f) (q : ℚ) :
    Represented K v (fun x => |f x| ^ (q:ℝ)) := by
  let T := hf.some
  let A := T.A.map (fun x : ℝ => |x| ^ (q:ℝ)) (Prepare.analytic_absPower T.unit q)
  have ha : A.value ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr T.unit) _).ne'
  refine ⟨⟨T.D,A,_,K.power T.gain q,ha,?_⟩⟩
  filter_upwards [T.identity] with x he
  rw [he,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rfl

theorem positive (hf : Represented K v f) (hp : ∀ᶠ x in p.u, 0 < f x) : ∀ᶠ x in p.l, 0 < f x := by
  let T := hf.some
  let u := T.A.eval T.D.z
  let a := T.A.value
  have hn : a ≠ 0 := T.unit
  have hs : ∀ᶠ x in p.l, 0 < u x / a := by
    have hu : Tendsto u p.l (𝓝 a) := T.A.tendsto T.D.limit
    have hh := hu.div_const a
    rw [div_self hn] at hh
    exact hh.eventually_const_lt zero_lt_one
  have hh : ∀ᶠ x in p.l, 0 < f x ↔ 0 < T.G x * a := by
    filter_upwards [T.identity,hs] with x he hs
    have he' : f x = (T.G x * a) * (u x / a) := by
      rw [he,mul_assoc,mul_div_cancel₀ _ hn]
    rw [he',mul_pos_iff_of_pos_right hs]
  have ht := K.positive (K.mul T.gain (K.const a))
    ((hp.and (hh.filter_mono p.le)).mono fun _ hx => hx.2.mp hx.1)
  exact (hh.and ht).mono fun _ hx => hx.1.mpr hx.2

theorem zero (hf : Represented K v f) (hp : f =ᶠ[p.u] 0) : f =ᶠ[p.l] 0 := by
  let T := hf.some
  have hu := (T.A.tendsto T.D.limit).eventually_ne T.unit
  have hh : T.G =ᶠ[p.u] 0 := by
    filter_upwards [hp,T.identity.filter_mono p.le,hu.filter_mono p.le] with x he hf hn
    exact (mul_eq_zero.mp (hf.symm.trans he)).resolve_right hn
  filter_upwards [T.identity,K.zero T.gain hh] with x he hx
  simp [he,hx]

end Represented
end Approx
end Speissegger.Subanalytic
