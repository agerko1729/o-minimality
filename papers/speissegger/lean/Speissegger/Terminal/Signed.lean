module

public import Speissegger.Terminal.Logarithmic

@[expose] public section

/-! # Signed integral powers in logarithmic motion -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal
open Prepare

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {S : Scalar.System} {U : Generic S.Index} (H : Regular S U) (D : State U)
  {G : RealAt S.Index} {β : Line S.Index → E} {p : E} {F : E × (ι → ℝ) → ℝ}
  {c : ι → RealAt S.Index}

theorem signed_power {e : Bool} {z : ℝ} (h : 0 < sign e*z) (k : ℤ) :
    z^k = sign e^k * |z|^((k:ℚ):ℝ) := by
  have hn : z ≠ 0 := right_ne_zero_of_mul h.ne'
  rw [power_log h k,Rat.cast_intCast,Real.rpow_def_of_pos (abs_pos.mpr hn),Real.log_abs,
    mul_comm (Real.log _)]

include H in
theorem Regular.logarithmic_int (hβ : Bounded U β p) (hG : Factor U G) (k : ℤ)
    (hc : ∀ i, Factor U (c i)) (w : ι → ℤ)
    (hl : ∀ i, Tendsto (fun x => c i (project x) * D.z x ^ w i) U.tested (𝓝 0))
    (ha : AnalyticAt ℝ F (p,0)) (hf : F (p,0) ≠ 0)
    (hs : ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) = G (project x) * D.z x ^ k *
      F (β (project x), fun i => c i (project x) * D.z x ^ w i) * (S.V x.1 x.2).1)
    (old : S.Index → ℝ) :
    Scalar.covered S U ∨ k = 0 ∧ ∃ C : Clock U, C.nearer old ∧
      ∃ q : ℚ, q ≠ 0 ∧ Tendsto (logarithmicSlope S D C) U.tested (𝓝 (q:ℝ)) := by
  obtain ⟨e,he⟩ := D.track.sign (D.nonzero.filter_mono U.tested_le)
  let g := fun t => G t * sign e ^ k
  let f := fun i t => c i t * sign e ^ w i
  let v := fun i => (w i : ℚ)
  have hg : Factor U g := hG.mul (Factor.const U _)
  have h₁ (i) : Factor U (f i) := (hc i).mul (Factor.const U _)
  have hp : ∀ᶠ x in U.tested, ∀ i, c i (project x)*D.z x ^ w i = sample D f v x i := by
    filter_upwards [he] with x he i
    rw [signed_power he (w i),← mul_assoc]
    rfl
  have ht (i) : Tendsto (fun x => sample D f v x i) U.tested (𝓝 0) :=
    (hl i).congr' (hp.mono fun _ h => h i)
  have hm : ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) =
      g (project x) * |D.z x|^((k:ℚ):ℝ) * F (β (project x),sample D f v x) * (S.V x.1 x.2).1 := by
    filter_upwards [he,hp,hs] with x he hp hs
    rw [hs,funext hp,signed_power he k,← mul_assoc]
  rcases H.logarithmic D hβ hg (k:ℚ) h₁ v ht ha hf hm old with he | ⟨hk,h⟩
  · exact .inl he
  exact .inr ⟨by exact_mod_cast hk,h⟩

end Speissegger.Terminal
