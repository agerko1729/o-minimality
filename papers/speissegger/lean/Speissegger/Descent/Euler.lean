module

public import Speissegger.Descent.Equation

/-!
# The linear correction from a monomial change of scale

If the limiting correction vanishes the depressed polynomial has smaller
order. A surviving correction requires a bounded new logarithmic gain
and an unrestricted old one.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior Hilbert16.Interior.Scene
open Speissegger.Prepare Speissegger.Terminal
namespace Speissegger.Descent

variable {S : Scalar.System} {U : Generic S.Index} {k : ℕ}


def Progress (T : Equation S U) (k : ℕ) : Prop :=
  Simple S U ∨ ∃ (T' : Equation S U) (j : ℕ), T'.HasOrder j ∧
    (j < k ∨ j = k ∧ ¬Controlled U T.old T.G ∧ Controlled U T'.old T'.G)

structure Euler (T : Equation S U) (k : ℕ) where
  D : Terminal.State U
  y : ℝ
  A : Kernel U y
  G : RealAt S.Index
  gain : Factor U G
  C : Clock U
  γ : ℝ
  limit : Tendsto D.z U.tested (𝓝 y)
  smaller : Controlled U T.old T.G → Bounded U (C.offset * G) 0
  a : Fin k → ℝ
  b : ℝ
  active : a ≠ 0
  penultimate : ∀ i, i.val+1 = k → a i = 0
  unit : b ≠ 0
  frozen : A.frozen = poly a b
  identity : ∀ᶠ x in U.tested, speed D.z x (S.V x.1 x.2) =
    (G (project x) * A.eval D.z x - γ / C.offset (project x) * D.z x) * (S.V x.1 x.2).1

namespace Euler
variable {T : Equation S U} (H : Euler T k)

lemma drop (T' : Equation S U) (he : T'.A.frozen = poly H.a H.b) : Progress T k := by
  obtain ⟨j,hj,ho⟩ := order_drop (F := T'.A.F) (p := T'.A.p) (v := T'.y)
    (.of_eq he) H.active H.penultimate H.unit
  exact .inr ⟨T',j,ho,.inl hj⟩

lemma uncorrected (hγ : H.γ = 0) : Progress T k := by
  have hi : ∀ᶠ x in U.tested, speed H.D.z x (S.V x.1 x.2) =
      H.G (project x) * H.A.eval H.D.z x * (S.V x.1 x.2).1 := by
    simpa only [hγ,zero_div,zero_mul,sub_zero] using H.identity
  let T' : Equation S U := ⟨H.D,H.y,H.A,H.G,H.gain,H.C.center,H.limit,hi⟩
  exact H.drop T' H.frozen

lemma small (hγ : H.γ ≠ 0) (hb : Bounded U (H.C.offset * H.G) 0) : Progress T k := by
  let A := ((Kernel.base hb H.y).mul H.A).sub
    ((Kernel.base (Bounded.const U H.γ) H.y).mul (Kernel.coordinate U H.y))
  have he : A.frozen = fun t => -H.γ * t := by
    funext t
    change 0 * H.A.frozen t - H.γ * t = -H.γ * t
    ring
  have hn : Root.slope A.F (A.p,H.y) ≠ 0 := by
    change deriv A.frozen H.y ≠ 0
    rw [he]
    simpa using hγ
  let G := fun t => (H.C.offset t)⁻¹
  have hg : Factor U G := (Factor.expr H.C.expr_offset).inv
  left
  refine ⟨⟨H.D,H.y,A,G,hg,H.C.center,H.limit,?_⟩,.inr hn⟩
  filter_upwards [H.identity,U.from_base.eventually H.C.valid] with x hx hc
  have he : A.eval H.D.z x = H.C.offset (project x) * H.G (project x) * H.A.eval H.D.z x -
    H.γ * H.D.z x := rfl
  rw [hx, he]
  unfold G
  field_simp

lemma inverse (hk : 2 ≤ k) {l : ℝ} (hn : ∀ᶠ t in U.base, (H.C.offset * H.G) t ≠ 0)
    (hb : Bounded U (fun t => ((H.C.offset * H.G) t)⁻¹) l) : Progress T k := by
  let B := (Kernel.base (Bounded.const U H.γ) H.y).mul (Kernel.base hb H.y)
  let A := H.A.sub (B.mul (Kernel.coordinate U H.y))
  have he : A.frozen = fun t => poly H.a H.b t - (H.γ * l) * t := by
    funext t
    change H.A.frozen t - (H.γ * l) * t = _
    rw [H.frozen]
  have hi : ∀ᶠ x in U.tested, speed H.D.z x (S.V x.1 x.2) =
      H.G (project x) * A.eval H.D.z x * (S.V x.1 x.2).1 := by
    filter_upwards [H.identity, U.from_base.eventually hn] with x hx hn
    change H.C.offset (project x) * H.G (project x) ≠ 0 at hn
    have he : A.eval H.D.z x = H.A.eval H.D.z x -
      H.γ * (H.C.offset (project x) * H.G (project x))⁻¹ * H.D.z x := rfl
    rw [hx,he]
    field_simp [left_ne_zero_of_mul hn, right_ne_zero_of_mul hn]
  let Q : Equation S U := ⟨H.D,H.y,A,H.G,H.gain,H.C.center,H.limit,hi⟩
  by_cases hl : l = 0
  · apply H.drop Q
    change A.frozen = poly H.a H.b
    simp [he,hl]
  have hc : Bounded U (H.C.offset * H.G) l⁻¹ := by
    simpa only [Function.comp_def, Pi.inv_apply, id_eq, inv_inv] using hb.comp (analyticAt_id.inv hl)
  have hu : ¬Controlled U T.old T.G := fun hh =>
    inv_ne_zero hl (tendsto_nhds_unique (hc.tendsto.mono_left U.line_le)
      ((H.smaller hh).tendsto.mono_left U.line_le))
  obtain ⟨j,hj,ho⟩ := order_corrected (F := A.F) (p := A.p) (v := H.y) (.of_eq he) hk H.unit
  refine .inr ⟨Q,j,ho,?_⟩
  rcases hj.lt_or_eq with hj | hj
  · exact .inl hj
  exact .inr ⟨hj,hu,_,hc⟩

include H in
theorem progress (hk : 2 ≤ k) : Progress T k := by
  by_cases hγ : H.γ = 0
  · exact H.uncorrected hγ
  rcases small_or_inverse ((Factor.expr H.C.expr_offset).mul H.gain) with hs | ⟨hn,l,hb⟩
  · exact H.small hγ hs
  exact H.inverse hk hn hb

end Euler
end Speissegger.Descent
