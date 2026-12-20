module

public import PeriodHodgeCoordinates.Projective

@[expose] public section

/-!
# Regular homogeneous representatives on a dense set
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}
variable {ι : Type} (p : Pt R → ι → ℂ)

def Field (t : Fin n → R) (j : ι) (q : Poly n) (a : ι → R) :=
  ∀ᶠ z in generic n,∀ (x : Pt R),coords t x = z → ∀ i,x (read t q) * ratio p i j x = x (a i)

variable {j : ι} {q : Poly n} {a : ι → R}
    (h : Holomorphic p t) (he : Field p t j q a)

include h he in
theorem collinear : ∀ x : Pt R,Collinear (x ∘ a) (p x) := by
  apply propagate p h
  filter_upwards [he] with z hy x hx k l
  simp only [comp_apply,← hy _ hx,ratio]
  ring

theorem nonzero {x : Pt R} (L : Lift p t x) (hn : p x j ≠ 0) : L.field (coords t x) j ≠ 0 := by
  obtain ⟨c,_,hv⟩ := L.realizes.self_of_nhds
  rw [L.u.center] at hv
  rw [hv] at hn
  exact right_ne_zero_of_mul hn

theorem persists {x : Pt R} (L : Lift p t x) (hn : p x j ≠ 0) :
    ∀ᶠ z in 𝓝 (coords t x),p (L.u.g z) j ≠ 0 := by
  filter_upwards [L.realizes,(L.analytic j).continuousAt.eventually_ne (nonzero p L hn)] with z hz he
  obtain ⟨c,hc,hh⟩ := hz
  rw [hh]
  exact mul_ne_zero hc he

include h he in
theorem leading {x : Pt R} (hn : p x j ≠ 0) : x (read t q) = x (a j) := by
  obtain ⟨L⟩ := h x
  have hv := determine (L.u.analytic (read t q)).continuousAt (L.u.analytic (a j)).continuousAt he (by
    filter_upwards [L.u.right,persists p L hn] with z hz hl hh
    simpa [ratio,hl] using hh _ hz j)
  simpa only [L.u.center] using hv

include h he in
theorem comparison {x : Pt R} (L : Lift p t x) (hn : p x j ≠ 0) (i : ι) :
    ∀ᶠ z in 𝓝 (coords t x),L.u.g z (read t q) * (L.field z i / L.field z j) = L.u.g z (a i) := by
  filter_upwards [persists p L hn,lift_eq p L i j] with z hz hl
  rw [← hl,comp_apply,ratio,leading p h he hz,← mul_div_assoc,div_eq_iff hz]
  exact collinear p h he _ j i

end SharpPeriods.HodgeCoordinates
