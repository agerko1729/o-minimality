module

public import Speissegger.Subanalytic.Extension
public import Speissegger.Subanalytic.Model
public import Speissegger.Subanalytic.Motion
public import Speissegger.Subanalytic.Smooth
public import Speissegger.Singular

@[expose] public section

/-!
# Scalar coverage from cut extension

In the separated case the algebra contains the log-velocity of
every affine state. At a nonzero rational resonance we shear once.
Preparing in the new state preserves all old monomial arguments.
-/

noncomputable section
open Set Filter Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Subanalytic.Phase
open Dulac Prepare Terminal Singular

variable {S : Scalar.System} {U : Generic S.Index}

theorem log_velocity (H : Regular S U) (D : State U) (K : Algebra (place U))
    (hK : ∀ f, (algebra U).mem f → K.mem f) (hy : K.mem last)
    (hp : K.mem (P S)) (hq : K.mem (Q S)) :
    ∃ f, K.mem f ∧ ∀ᶠ x in U.tested, dot S D.v x = f x * P S x := by
  have hfac {g : RealAt S.Index} (hg : Factor U g) : K.mem (g ∘ project) :=
    hK _ (project_factor hg)
  have hz : K.mem D.z := K.div (K.sub hy (hfac D.hb)) (hfac D.hR)
  have hg := K.add (hfac D.hb.derivative) (K.mul (hfac D.hR.derivative) hz)
  have hf := K.div (K.div (K.div (K.sub hq (K.mul hp hg)) (hfac D.hR)) hz) hp
  refine ⟨_,hf,?_⟩
  filter_upwards [D.differential,D.log_deriv,H.nz] with x hd hl hn
  change speed D.v x _ = _
  rw [hl.2,hd.2]
  simp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Function.comp_apply,
    div_mul_cancel₀ _ hn]

theorem gap_cover (H : Regular S U) (A : Offset (algebra U) last)
    (hp : A.gap.extension.mem (P S)) (hq : A.gap.extension.mem (Q S)) :
    Scalar.covered S U := by
  obtain ⟨D,hD⟩ := gap_state A
  have run (W : State U) {r : RealAt S.Index} (hr : Factor U r)
      (he : ∀ᶠ x in U.tested, D.z x = r (project x)*W.z x) (old : S.Index → ℝ) :
      Scalar.covered S U ∨ ∃ C : Clock U, C.nearer old ∧ ∃ q : ℚ, q ≠ 0 ∧
        Tendsto (logarithmicSlope S W C) U.tested (𝓝 (q:ℝ)) := by
    obtain ⟨f,hf,he'⟩ := log_velocity H W A.gap.extension
      (fun _ hf => A.gap.includes hf) A.member hp hq
    exact motion H A.gap W hr ((hD.and he).mono fun _ h => h.1.trans h.2) hf he' old
  rcases run D (Factor.const U 1) (.of_forall fun _ => (one_mul _).symm) (fun _ => 0)
    with h | ⟨C,_,q,_,ht⟩
  · exact h
  obtain ⟨W,r,hr,he,hm⟩ := tilt H D C q ht
  rcases run W hr he C.center with h | ⟨B,hB,q',hn,hv⟩
  · exact h
  have hu := (slope_nearer W hB hm).mono_left U.tested_le
  have hc : (q':ℝ) = 0 := tendsto_nhds_unique (hv.mono_left U.tested_le) hu
  exact (hn (Rat.cast_eq_zero.mp hc)).elim

theorem cover (H : Regular S U)
    (hV : ∀ J : Algebra (place U), (∀ f, (algebra U).mem f → J.mem f) → J.mem last →
      J.mem (P S) ∧ J.mem (Q S)) : Scalar.covered S U := by
  rcases (cuts U).alternatives (distinct U) with h | h
  · obtain ⟨J,hJ,hy,hf⟩ := h.algebra
    obtain ⟨hp,hq⟩ := hV J hJ hy
    have he : SmoothSlope U (P S) (Q S) := regular_state (hf _ (J.div hq hp))
    exact he.cover H
  obtain ⟨A⟩ := h
  obtain ⟨hp,hq⟩ := hV A.gap.extension (fun _ hf => A.gap.includes hf) A.member
  exact gap_cover H A hp hq

theorem respects_cover {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (a : S.Index → A) {V : A × Plane → Plane}
    (hV : Respects V) (he : ∀ i x, S.V i x = V (a i,x)) (H : Regular S U) :
    Scalar.covered S U := by
  apply cover H
  intro J hJ hy
  have hv := hV J (position_mem a hJ hy)
  exact ⟨J.congr (hv (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (.of_forall fun x => congrArg Prod.fst (he x.1 x.2).symm),
    J.congr (hv (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (.of_forall fun x => congrArg Prod.snd (he x.1 x.2).symm)⟩

end Speissegger.Subanalytic.Phase
