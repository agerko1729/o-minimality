module

public import PeriodHodgeCurves.Projective

@[expose] public section

/-!
# A finite cover by regular lifts of projective coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open RationalEtale RationalFunctions HodgeCoordinates
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  {ι : Type} (p : Pt R → ι → ℂ)

def Nonzero := ∀ x,∃ j,p x j ≠ 0

def Useful : Set R := {r | ∃ (a : ι → R) (j : ι),a j = r ∧ ∀ x : Pt R,Collinear (x ∘ a) (p x)}

theorem cover [IsNoetherianRing R] (h : Regular p) (hp : Nonzero p) :
    ∃ s : Finset R,(s : Set R) ⊆ Useful p ∧ ∀ x : Pt R,∃ r : s,x r.val ≠ 0 := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Useful p)).mp
    (isNoetherian_def.mp (inferInstanceAs (IsNoetherianRing R)) (Ideal.span (Useful p)))
  refine ⟨s,hs,fun x => ?_⟩
  by_contra! v
  have hu : Ideal.span (Useful p) ≤ RingHom.ker x := by
    rw [show Ideal.span (Useful p) = Ideal.span (s : Set R) from he]
    exact Ideal.span_le.mpr fun b hb => v ⟨b,hb⟩
  obtain ⟨j,hj⟩ := hp x
  obtain ⟨a,ha,hk⟩ := h x j hj
  exact ha (hu (Ideal.subset_span ⟨a,j,rfl,hk⟩))

theorem equal_ratio (hp : Nonzero p) {x : Pt R} {a : ι → R} {k : ι}
    (h : Collinear (x ∘ a) (p x)) (hk : x (a k) ≠ 0) (i j : ι) :
    ratio p i j x = x (a i) / x (a j) := by
  obtain ⟨s,hs⟩ := hp x
  have hv : p x k ≠ 0 := right_ne_zero_of_mul ((h k s) ▸ mul_ne_zero hk hs)
  have e (b) : x (a k) * p x b = p x k * x (a b) := (h k b).trans (mul_comm _ _)
  unfold ratio
  rw [← mul_div_mul_left _ _ hk,e,e,mul_div_mul_left _ _ hv]

end SharpPeriods.HodgeCurves
