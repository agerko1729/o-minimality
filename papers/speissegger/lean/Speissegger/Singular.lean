module

public import Speissegger.Singular.Resolution
public import Speissegger.Singular.Annular
public import Speissegger.Singular.Tilt
public import Speissegger.Descent

@[expose] public section

/-!
# Scalar coverage for analytic state families

First resolve the denominator in a moving affine coordinate.
On the annulus, compare the numerator there and, if necessary,
compare once more after removing the rational limiting slope.
Both comparisons use the same prepared denominator.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare Terminal

variable {S : Scalar.System} {U : Generic S.Index}

theorem SmoothSlope.cover (h : SmoothSlope U (P S) (Q S)) (H : Regular S U) :
    Scalar.covered S U := by
  obtain ⟨D,y,ht,hf⟩ := h
  rcases (regular_motion H D hf).normalized ht with hz | ⟨g,A,hg,_,ha,he⟩
  · apply H.stationary D
    filter_upwards [hz,H.nz] with x hx hn
    exact (div_eq_zero_iff.mp hx).resolve_right hn
  refine Descent.regular H D A hg ht ?_ ha
  filter_upwards [he,H.nz] with x hx hn
  exact (div_eq_iff hn).mp hx

theorem Annulus.run (A : Annulus U (P S) (Q S)) (H : Regular S U)
    (W : State U) {r : RealAt S.Index} (hr : Factor U r)
    (he : ∀ᶠ x in U.tested, A.D.z x = r (project x) * W.z x) (old : S.Index → ℝ) :
    Scalar.covered S U ∨ ∃ C : Clock U, C.nearer old ∧
      ∃ q : ℚ, q ≠ 0 ∧ Tendsto (logarithmicSlope S W C) U.tested (𝓝 (q:ℝ)) := by
  rcases A.compare W H hr he with h | h | ⟨g,k,M,hg,hv,hm⟩
  · exact .inl h
  · exact .inl (h.cover H)
  rcases H.logarithmic_int W M.bounded hg k M.hc M.n M.small M.analytic hv hm old with h | ⟨_,h⟩
  · exact .inl h
  exact .inr h

theorem Annulus.cover (A : Annulus U (P S) (Q S)) (H : Regular S U) :
    Scalar.covered S U := by
  rcases A.run H A.D (Factor.const U 1) (.of_forall fun _ => (one_mul _).symm) (fun _ => 0)
    with h | ⟨C,_,q,_,ht⟩
  · exact h
  obtain ⟨W,r,hr,he,hm⟩ := tilt H A.D C q ht
  rcases A.run H W hr he C.center with h | ⟨B,hB,q',hn,hv⟩
  · exact h
  have hu := (slope_nearer W hB hm).mono_left U.tested_le
  have hc : (q':ℝ) = 0 := tendsto_nhds_unique (hv.mono_left U.tested_le) hu
  exact (hn (Rat.cast_eq_zero.mp hc)).elim

/-- Coverage for any analytic state families, without an assumption
on the vanishing orders of the numerator and denominator. -/
theorem cover (H : Regular S U) (D : State U) (y : ℝ) (ht : Tendsto D.z U.tested (𝓝 y))
    (hp : Family U D.z y (P S)) (hq : Family U D.z y (Q S)) :
    Scalar.covered S U := by
  rcases resolve D y ht hp hq H.nz with h | ⟨⟨A⟩⟩
  · exact h.cover H
  exact A.cover H

end Speissegger.Singular
