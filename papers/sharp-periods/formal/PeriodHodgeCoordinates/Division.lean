module

public import PeriodHodgeCoordinates.Expansion
public import PeriodHodgeCoordinates.Krull

@[expose] public section

/-!
# Analytic divisibility implies regular divisibility at a smooth point
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}
variable {x : Pt R} (u : RationalSections.Local t x)

variable {d : Fin n → Derivation ℂ R R}

theorem division [Algebra.Smooth ℂ R] (ht : Variation.Coordinates t d) {a b : R} {g : V n → ℂ}
    (ha : AnalyticAt ℂ g (coords t x))
    (he : ∀ᶠ y in 𝓝 (coords t x),u.g y b * g y = u.g y a) :
    ∃ c e : R,x e ≠ 0 ∧ e*a = b*c := by
  have _ := Algebra.FiniteType.isNoetherianRing ℂ R
  apply clear_local
  intro k
  obtain ⟨p,hp⟩ := expansion ha k
  refine ⟨realize x t p,detects u ht k ?_⟩
  have hk := (Jet.bounded (analytic u b).continuousAt).multiply hp
  rw [zero_add] at hk
  refine hk.congr' ?_ .rfl
  filter_upwards [in_coordinates u p,(shift (coords t x)).eventually he] with y hy ho
  simp only [image] at hy ⊢
  rw [map_sub,map_mul,hy,← ho,mul_sub]

theorem denominators {ι : Type} [Fintype ι] {b : R} {a : ι → R}
    (h : ∀ i,∃ c e : R,x e ≠ 0 ∧ e*a i = b*c) :
    ∃ (e : R) (v : ι → R),x e ≠ 0 ∧ ∀ i,e * a i = b * v i := by
  choose c e he hc using h
  let u := ∏ i,e i
  have hu : x u ≠ 0 := by
    rw [show u = _ from rfl,map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => he i
  have hd (i) : e i ∣ u := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose v hv using hd
  refine ⟨u,fun i => c i * v i,hu,fun i => ?_⟩
  rw [hv i,mul_right_comm,hc,mul_assoc]

end SharpPeriods.HodgeCoordinates
