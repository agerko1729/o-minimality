module

public import Speissegger.Terminal.Factors
public import Speissegger.Terminal.Motion
public import Speissegger.Scalar.Slope

@[expose] public section

/-! # Logarithmic motion with vanishing mixed profiles -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal
open Diagonal Prepare

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {S : Scalar.System} {U : Generic S.Index} (H : Regular S U) (D : State U)
  {G : RealAt S.Index} {β : Line S.Index → E} {p : E} {F : E × (ι → ℝ) → ℝ}
  {c : ι → RealAt S.Index}

include H in
theorem Regular.logarithmic (hβ : Bounded U β p) (hG : Factor U G) (k : ℚ)
    (hc : ∀ i, Factor U (c i)) (w : ι → ℚ)
    (hl : ∀ i, Tendsto (fun x => c i (project x) * |D.z x|^(w i:ℝ)) U.tested (𝓝 0))
    (ha : AnalyticAt ℝ F (p,0)) (hf : F (p,0) ≠ 0)
    (hs : ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) = G (project x) * |D.z x|^(k:ℝ) *
      F (β (project x), fun i => c i (project x)*|D.z x|^(w i:ℝ)) * (S.V x.1 x.2).1)
    (old : S.Index → ℝ) :
    Scalar.covered S U ∨ k = 0 ∧ ∃ C : Clock U, C.nearer old ∧
      ∃ q : ℚ, q ≠ 0 ∧ Tendsto (logarithmicSlope S D C) U.tested (𝓝 (q:ℝ)) := by
  rcases hG.either with he | hn
  · left
    apply H.stationary_log D
    filter_upwards [U.from_base.eventually he,hs] with x he hs
    rw [hs,he,Pi.zero_apply,zero_mul,zero_mul,zero_mul]
  obtain ⟨P⟩ := packet_factors D old hβ hG hn hc (w := w) hl
  obtain ⟨b,_,B⟩ := H.frame D P.C
  let f := fun z => P.unit z * F (P.shape z)
  have h₁ : AnalyticAt ℝ f (P.point,0) := P.analytic_unit.mul (ha.comp_of_eq P.analytic_shape P.anchor)
  have h₂ : f (P.point,0) ≠ 0 := by
    simp only [f,P.anchor]
    exact mul_ne_zero P.active hf
  let gain := fun x : Point S.Index => P.amplitude x.1*Real.exp ((P.weight:ℝ)*P.C.log x+(k:ℝ)*D.v x)
  have ht : Track U gain := by
    refine ((Track.parameter U P.amplitude).mul ((P.C.track_exp P.weight).mul (D.track_exp k))).congr ?_
    exact .of_forall fun x => by simp only [Pi.mul_apply,gain,Real.exp_add]
  have hm : ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) =
      gain x * f (P.A.current P.C.log D.v x) * speed P.C.log x (S.V x.1 x.2) := by
    filter_upwards [hs,P.read,P.gain,euler_time (S := S) P.C,D.power_exp k] with x hs he hg hd hpow
    change speed D.v x _ = G (project x) * |D.z x|^(k:ℝ) *
      F (β (project x), sample D c w x) * (S.V x.1 x.2).1 at hs
    rw [hs,hd,he,hpow]
    unfold gain f
    rw [Real.exp_add]
    linear_combination Real.exp ((k:ℝ)*D.v x) * F (P.shape (P.A.current P.C.log D.v x)) *
      speed P.C.log x (S.V x.1 x.2) * hg
  let A : Scalar.Sheet S U :=
    ⟨P.C.log,D.v,b,B,(P.C.log_deriv.and D.log_deriv).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
     pack (P.J → ℂ),Scene.Profiles.count P.J,P.point,P.A.pick,P.A.r,P.A.β,P.A.nontrivial,
     P.limit,f,h₁,h₂,P.amplitude,P.positive,P.weight,k,ht,hm⟩
  rcases A.or_resonance with he | ⟨_,hk,q,hq,hlim,_⟩
  · exact .inl he
  exact .inr ⟨hk,P.C,P.nearer,q,hq,hlim.congr' (H.slope_eq D P.C (f := A.ratio) hm)⟩

end Speissegger.Terminal
