module

public import PeriodHodgeArcs.Limit

@[expose] public section

/-!
# A sufficient local extension condition on a projective closure
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)
open HodgeCoordinates
variable {ι : Type} (p : Pt R → ι → ℂ)
variable [Fintype ι] {r : ℕ} (b : Fin r → R)

/-- Local holomorphic coordinates on the projective closure, allowing
an algebraic change of generators. Only on the original chart must
the resulting vector represent the prescribed projective point. -/
def OnClosure := (∀ x : Pt R,∃ j,x (b j) ≠ 0) ∧ ∀ j y,y ∈ closure (locus b j) →
  ∃ (s : ℕ) (A : ι → Fin s → R) (g : V r → V s),AnalyticAt ℂ g y ∧
    ∀ᶠ z in 𝓝 y,∀ x : Pt R,x (b j) ≠ 0 → inChart b j x = z →
      ∃ c : ℂ,c ≠ 0 ∧ ∀ i,p x i = c * ∑ k,x (A i k) * g z k

theorem closure_test (hp : Nonzero p) (h : OnClosure p b) : HolomorphicExtension p := by
  apply (meromorphic p hp).mpr
  intro x hx i k
  obtain ⟨j,u,hu,hy,he⟩ := limit b h.1 x hx
  obtain ⟨s,A,g,hg,hp⟩ := h.2 j _ hy
  have hc := analyticAt_pi_iff.mp (hg.comp hu)
  let f (i : ι) (z : ℂ) := ∑ k,x z (A i k) * g (u z) k
  have hm (i) : MeromorphicAt (f i) 0 := MeromorphicAt.fun_sum fun a _ => (hx _).mul (hc a).meromorphicAt
  apply ((hm i).div (hm k)).congr
  filter_upwards [he,(hu.continuousAt.eventually hp).filter_mono nhdsWithin_le_nhds] with z hv hv'
  obtain ⟨c,hc,h⟩ := hv' _ hv.1 hv.2.symm
  change f i z / f k z = p (x z) i / p (x z) k
  rw [h i,h k,mul_div_mul_left _ _ hc]

end SharpPeriods.HodgeArcs
