module

public import Speissegger.Descent.Euler
public import Speissegger.Descent.Scale
public import Speissegger.Prepare.Rescale

/-! # Rescaling a depressed equation around a nearer clock -/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior Hilbert16.Interior.Scene
open Speissegger.Prepare Speissegger.Terminal
namespace Speissegger.Descent

variable {S : Scalar.System} {U : Generic S.Index} {k : ℕ}


lemma power_last (s : ℝ) (hk : 1 ≤ k) : s^k = s^(k-1) * s := by
  rw [← pow_succ,Nat.sub_add_cancel hk]

theorem Reduced.rescale {T : Equation S U} (H : Reduced T k) (hk : 2 ≤ k)
    (L : Prepare.Scale U H.c H.D.z) : Progress T k := by
  obtain ⟨P,C,γ,hC,hr⟩ := monomial_scale L T.old
  let D := H.D.scale P.small.factor P.nz
  have hd := H.D.scale_z P.small.factor P.nz
  have hl : Tendsto D.z U.tested (𝓝 P.y) := P.limit.congr' (hd.mono fun _ h => h.symm)
  have he : ∀ᶠ x in U.tested, H.D.z x = P.r (project x) * D.z x := by
    filter_upwards [hd,U.from_base.eventually P.nz] with x hx hn
    rw [hx,mul_div_cancel₀ _ hn]
  let G := fun t => T.G t * P.r t^(k-1)
  have hg : Factor U G := T.gain.mul (P.small.factor.pow _)
  let A := P.kernel H.A
  have ha : A.frozen = poly P.d H.A.value := funext (P.frozen H.A)
  have hs : ∀ᶠ x in U.tested, speed D.z x (S.V x.1 x.2) =
      (G (project x) * A.eval D.z x - γ / C.offset (project x) * D.z x) * (S.V x.1 x.2).1 := by
    filter_upwards [H.identity,P.identity H.A he,H.D.scale_speed P.small.factor P.nz,
      U.from_base.eventually P.nz,U.from_base.eventually hr,U.from_base.eventually C.valid]
      with x hi he hs hn hr hc
    have hdx : dx P.r (project x) = γ * P.r (project x) / C.offset (project x) := by
      rw [← hr,mul_div_cancel_left₀ _ hc]
    rw [hs,hi,he,hdx,power_last _ (show 1 ≤ k by omega)]
    unfold G A D
    field_simp
  let R : Euler T k := ⟨D,P.y,A,G,hg,C,γ,hl,fun h => h.smaller T.gain hC P.small hk,
    P.d,H.A.value,P.active,fun i hi => P.zero i (H.penultimate i hi),H.unit,ha,hs⟩
  exact R.progress hk

end Speissegger.Descent
