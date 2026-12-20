module

public import PeriodHodgeArcs.Branches

@[expose] public section

/-!
# Regular projective coordinates extend along every meromorphic arc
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

def Extends := ∀ x : ℂ → Pt R,Arc x → ∀ i j,MeromorphicAt (ratio p i j ∘ x) 0

theorem regular_extends [IsNoetherianRing R] (h : Regular p) (hp : Nonzero p) : Extends p := by
  intro x hx i j
  obtain ⟨s,hs,he⟩ := cover p h hp
  have hu : ∃ r : s,∀ᶠ z in 𝓝[≠] (0:ℂ),x z r.val ≠ 0 := by
    by_contra hv
    have hw (r : s) : ∀ᶠ z in 𝓝[≠] (0:ℂ),x z r.val = 0 :=
      (hx r.val).eventually_eq_zero_or_eventually_ne_zero.resolve_right fun e => hv ⟨r,e⟩
    obtain ⟨z,hz⟩ := (eventually_all.mpr hw).exists
    obtain ⟨r,hr⟩ := he (x z)
    exact hr (hz r)
  obtain ⟨r,hr⟩ := hu
  obtain ⟨a,k,hk,hc⟩ := hs r.prop
  exact ((hx (a i)).div (hx (a j))).congr (hr.mono fun z hz =>
    (equal_ratio p hp (hc (x z)) (k:=k) (by rwa [hk]) i j).symm)

end SharpPeriods.HodgeArcs
