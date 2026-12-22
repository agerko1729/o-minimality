module

public import Speissegger.Terminal.Packet

@[expose] public section

/-! # Reading analytic data from the prepared weights -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal
open Diagonal Prepare

variable {α E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {U : Generic α} {D : State U} {old : α → ℝ}
  {g g' : RealAt α} {y : Point α → E} {p : E} {y' : Point α → F} {p' : F} {pure pure' : Prop}

theorem Packet.transport (P : Packet D old g y p pure) (h : pure' → pure)
    {v : E → F} (hv : AnalyticAt ℝ v p) (hp : v p = p') {u : E → ℝ}
    (hu : AnalyticAt ℝ u p) (hn : u p ≠ 0)
    (he : ∀ᶠ x in U.tested, y' x = v (y x))
    (hg : ∀ᶠ x in U.tested, g' (project x) = g (project x) * u (y x)) :
    Nonempty (Packet D old g' y' p' pure') := by
  refine ⟨⟨P.C,P.nearer,P.J,P.A,fun hv => P.univariate (h hv),P.point,P.limit,
    P.amplitude,P.weight,v ∘ P.shape,fun z => P.unit z * u (P.shape z),
    hv.comp_of_eq P.analytic_shape P.anchor,
    P.analytic_unit.mul (hu.comp_of_eq P.analytic_shape P.anchor),
    (congrArg v P.anchor).trans hp,mul_ne_zero P.active (by rw [P.anchor]; exact hn),
    P.positive,?_,?_⟩⟩
  · filter_upwards [he,P.read] with x he hr
    exact he.trans (congrArg v hr)
  filter_upwards [hg,P.gain,P.read] with x hg hG hr
  rw [hg,← mul_assoc,hG,hr,mul_assoc]

theorem Packet.map (P : Packet D old g y p pure) (h : pure' → pure)
    {v : E → F} (hv : AnalyticAt ℝ v p) (hp : v p = p')
    (he : ∀ᶠ x in U.tested, y' x = v (y x)) :
    Nonempty (Packet D old g y' p' pure') :=
  P.transport h hv hp (u := fun _ => 1) analyticAt_const one_ne_zero he
    (.of_forall fun _ => (mul_one _).symm)

variable (D : State U) (old : α → ℝ) {β : Line α → E} {f : ι → RealAt α} {w : ι → ℚ}

theorem packet_bounded (hb : Bounded U β p)
    (hg : RealExpr U g) (hn : ∀ᶠ z in U.base, g z ≠ 0) (hf : ∀ i, RealExpr U (f i))
    (hl : ∀ i, Tendsto (fun x => sample D f w x i) U.tested (𝓝 0)) :
    Nonempty (Packet D old g (fun x => (β (project x),sample D f w x)) (p,0) (w = 0)) := by
  obtain ⟨B⟩ := hb
  let J := B.I ⊕ ι
  let q : J → RealAt α := Sum.elim (fun i t => B.x t i) f
  let v : J → ℚ := Sum.elim (fun _ => 0) w
  let b : J → ℝ := Sum.elim B.p (fun _ => 0)
  have hq (j : J) : RealExpr U (q j) := by
    cases j with
    | inl i => exact B.controlled i
    | inr i => exact hf i
  have ht (j : J) : Tendsto (fun x => sample D q v x j) U.tested (𝓝 (b j)) := by
    cases j with
    | inl i => simpa [sample,q,v,b,Function.comp_def] using (tendsto_pi_nhds.mp B.limit i).comp U.from_base
    | inr i => exact hl i
  have hz (j : J) (h : v j ≠ 0) : b j = 0 := by
    cases j with
    | inl i => exact (h rfl).elim
    | inr i => rfl
  obtain ⟨P⟩ := packet_expr D old hg hn hq ht hz
  have hv (h : w = 0) : v = 0 := by funext j; cases j <;> simp [v,h]
  let a := fun z : J → ℝ => (B.read (z ∘ Sum.inl),z ∘ Sum.inr)
  have h₁ : AnalyticAt ℝ (fun z : J → ℝ => z ∘ Sum.inl) b := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (Sum.inl i : J) : (J → ℝ) →L[ℝ] ℝ).analyticAt b
  have h₂ : AnalyticAt ℝ (fun z : J → ℝ => z ∘ Sum.inr) b := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (Sum.inr i : J) : (J → ℝ) →L[ℝ] ℝ).analyticAt b
  have ha : AnalyticAt ℝ a b := (B.analytic.comp_of_eq h₁ rfl).prod h₂
  refine P.map hv ha (Prod.ext B.at_point rfl) ?_
  filter_upwards [U.from_base.eventually B.equal] with x he
  have hu : sample D q v x ∘ Sum.inl = B.x (project x) := by funext i; simp [sample,q,v]
  exact Prod.ext (he.trans (congrArg B.read hu.symm)) rfl

end Speissegger.Terminal
