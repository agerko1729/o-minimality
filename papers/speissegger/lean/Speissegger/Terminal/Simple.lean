module

public import Speissegger.Terminal.Factors
public import Speissegger.Terminal.Motion
public import Speissegger.Scalar.Simple

@[expose] public section

/-! # Scalar equations with a simple or nonvanishing frozen analytic right-hand side -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal
open Diagonal Prepare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Scalar.System} {U : Generic S.Index} (H : Regular S U) (D : State U)
  {G : RealAt S.Index} {β : Line S.Index → E} {p : E} {F : E × ℝ → ℝ} {u : ℝ}

include H in
theorem Regular.simple (hβ : Bounded U β p) (hG : Factor U G)
    (ha : AnalyticAt ℝ F (p,u)) (hl : Tendsto D.z U.tested (𝓝 u))
    (hs : ∀ᶠ x in U.tested,
      speed D.z x (S.V x.1 x.2) = G (project x) * F (β (project x), D.z x) * (S.V x.1 x.2).1)
    (hf : F (p,u) ≠ 0 ∨ Root.slope F (p,u) ≠ 0) : Scalar.covered S U := by
  rcases hG.either with he | hn
  · apply H.stationary D
    filter_upwards [U.from_base.eventually he,hs] with x he hs
    rw [hs,he,Pi.zero_apply,zero_mul,zero_mul]
  obtain ⟨P⟩ := packet_base D (fun _ => 0) hβ hG hn
  obtain ⟨b,B,_⟩ := H.frame D P.C
  have hw := P.univariate trivial
  have hr (i) : P.A.r i ≠ 0 := (P.A.nontrivial i).resolve_right (by simp [hw])
  let cur := Damping.arg P.A.r P.A.pick P.C.log
  have hc : P.A.current P.C.log D.v = cur := by
    funext x
    simp [Array2.current,joint,hw,cur,Damping.arg,monomials]
  have hcur : Tendsto cur U.tested (𝓝 (P.point,0)) := hc ▸ P.limit
  let Y := Space (P.J → ℂ) (Scene.Profiles.count P.J)
  let f := fun w : Y × ℝ => P.unit w.1 * F (P.shape w.1,w.2)
  have hfst : AnalyticAt ℝ (Prod.fst : Y × ℝ → Y) ((P.point,0),u) := analyticAt_fst
  have h₀ : AnalyticAt ℝ (fun w : Y × ℝ => (P.shape w.1,w.2)) ((P.point,0),u) :=
    (P.analytic_shape.comp_of_eq hfst rfl).prod analyticAt_snd
  have h₁ : AnalyticAt ℝ f ((P.point,0),u) :=
    (P.analytic_unit.comp_of_eq hfst rfl).mul (ha.comp_of_eq h₀ (congrArg (fun t => (t,u)) P.anchor))
  have h₂ : f ((P.point,0),u) ≠ 0 ∨ Root.slope f ((P.point,0),u) ≠ 0 := by
    rcases hf with hf | hf
    · left
      simp only [f,P.anchor]
      exact mul_ne_zero P.active hf
    right
    change deriv (fun t => P.unit (P.point,0) * F (P.shape (P.point,0),t)) u ≠ 0
    rw [P.anchor,deriv_const_mul_field]
    exact mul_ne_zero P.active hf
  have ht : Track U (Action.gain P.weight P.amplitude P.C.log) :=
    (Track.parameter U P.amplitude).mul (P.C.track_exp P.weight)
  have hm : ∀ᶠ x in U.tested, speed D.z x (S.V x.1 x.2) =
      Action.gain P.weight P.amplitude P.C.log x * f (cur x,D.z x) * speed P.C.log x (S.V x.1 x.2) := by
    filter_upwards [hs,P.read,P.gain,euler_time (S := S) P.C] with x hs he hg hd
    simp only [Function.comp_apply,hc] at he hg
    rw [hs,hd,he]
    unfold Action.gain f
    linear_combination F (P.shape (cur x),D.z x) * speed P.C.log x (S.V x.1 x.2) * hg
  let A : Scalar.SimpleChart S U :=
    ⟨P.C.log,D.z,b,B,(P.C.log_deriv.and D.differential).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
     pack (P.J → ℂ),Scene.Profiles.count P.J,P.point,u,P.A.pick,P.A.r,hr,
     hcur,hl,f,h₁,P.amplitude,P.positive,P.weight,ht,hm⟩
  exact A.covered h₂

end Speissegger.Terminal
