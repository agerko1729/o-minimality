module

public import Speissegger.Terminal.Transport

@[expose] public section

/-!
# A single packet for analytic factors

Split each coefficient into an algebraic expression and a bounded
unit. Incorporate all the units into the bounded base tuple. A
vanishing mixed profile stays vanishing after division by the unit.
-/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal
open Prepare

variable {α E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {U : Generic α} (D : State U) (old : α → ℝ)
  {g : RealAt α} {β : Line α → E} {p : E} {f : ι → RealAt α} {w : ι → ℚ}

theorem packet_factors (hb : Bounded U β p)
    (hg : Factor U g) (hn : ∀ᶠ z in U.base, g z ≠ 0) (hf : ∀ i, Factor U (f i))
    (hl : ∀ i, Tendsto (fun x => sample D f w x i) U.tested (𝓝 0)) :
    Nonempty (Packet D old g (fun x => (β (project x),sample D f w x)) (p,0) (w = 0)) := by
  let G := fun j : Option ι => j.elim g f
  have hG (i) : Factor U (G i) := by
    cases i with
    | none => exact hg
    | some i => exact hf i
  choose q v a hq hv ha he using hG
  have hq₀ : ∀ᶠ z in U.base, q none z ≠ 0 := by
    filter_upwards [hn,he none] with z hn he
    change g z = q none z*v none z at he
    exact left_ne_zero_of_mul (he ▸ hn)
  let V : Line α → Option ι → ℝ := fun z i => v i z
  have hV : Bounded U V a := Bounded.pi hv
  let Q := fun i => q (some i)
  have hQ (i) : RealExpr U (Q i) := hq (some i)
  have hs (i) : ∀ᶠ x in U.tested,
      sample D f w x i = sample D Q w x i * v (some i) (project x) := by
    filter_upwards [U.from_base.eventually (he (some i))] with x he
    change f i (project x) = q (some i) (project x)*v (some i) (project x) at he
    unfold sample Q
    rw [he,mul_right_comm]
  have ht (i) : Tendsto (fun x => sample D Q w x i) U.tested (𝓝 0) := by
    have hh := (hv (some i)).tendsto.comp U.from_base
    have hh' := (hl i).div hh (ha (some i))
    rw [zero_div] at hh'
    refine hh'.congr' ?_
    filter_upwards [hs i,hh.eventually_ne (ha (some i))] with x hs hn
    exact (div_eq_iff hn).mpr hs
  obtain ⟨P⟩ := packet_bounded D old (hb.pair hV) (hq none) hq₀ hQ ht
  let Y := (E × (Option ι → ℝ)) × (ι → ℝ)
  let p₀ : Y := ((p,a),0)
  let l := fun x : Y => (x.1.1,fun i : ι => x.2 i * x.1.2 (some i))
  let u := fun x : Y => x.1.2 none
  have hj (i) : AnalyticAt ℝ (fun x : Y => x.1.2 i) p₀ :=
    ((ContinuousLinearMap.proj i : (Option ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hk (i) : AnalyticAt ℝ (fun x : Y => x.2 i) p₀ :=
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  have hh : AnalyticAt ℝ l p₀ :=
    (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi fun i => (hk i).mul (hj (some i)))
  have hp : l p₀ = (p,0) := by refine Prod.ext rfl (funext fun i => ?_); exact zero_mul _
  refine P.transport id hh hp (u := u) (hj none) (ha none) ?_ ?_
  · filter_upwards [eventually_all.mpr hs] with x h
    exact Prod.ext rfl (funext h)
  exact U.from_base.eventually (he none)

theorem packet_base (hb : Bounded U β p) (hg : Factor U g) (hn : ∀ᶠ z in U.base, g z ≠ 0) :
    Nonempty (Packet D old g (β ∘ project) p True) := by
  obtain ⟨P⟩ := packet_factors D old hb hg hn (f := fun _ : Empty => 0) (w := 0)
    (fun i => Empty.elim i) (fun i => Empty.elim i)
  exact P.map (fun _ => rfl) analyticAt_fst rfl (.of_forall fun _ => rfl)

end Speissegger.Terminal
