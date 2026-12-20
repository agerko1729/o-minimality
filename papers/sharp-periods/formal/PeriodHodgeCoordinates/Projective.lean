module

public import PeriodHodgeCoordinates.Affine

@[expose] public section

/-!
# Holomorphic projective coordinates on an affine chart
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}
variable {ι : Type} (p : Pt R → ι → ℂ)

structure Lift (t : Fin n → R) (x : Pt R) where
  u : RationalSections.Local t x
  field : V n → ι → ℂ
  analytic : ∀ i,AnalyticAt ℂ (fun y => field y i) (coords t x)
  realizes : ∀ᶠ y in 𝓝 (coords t x),∃ c : ℂ,c ≠ 0 ∧ p (u.g y) = c • field y

def ratio (i j : ι) (x : Pt R) := p x i / p x j

theorem lift_eq {x : Pt R} (L : Lift p t x) (i j : ι) :
    ratio p i j ∘ L.u.g =ᶠ[𝓝 (coords t x)] fun y => L.field y i / L.field y j := by
  filter_upwards [L.realizes] with y hy
  obtain ⟨c,hc,he⟩ := hy
  simp only [comp_apply,ratio,he,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]

def Holomorphic (t : Fin n → R) := ∀ x,Nonempty (Lift p t x)

theorem ratios (h : Holomorphic p t) (i j : ι) : Ratio t (ratio p i j) := by
  intro x
  obtain ⟨L⟩ := h x
  exact ⟨L.u,_,_,L.analytic i,L.analytic j,lift_eq p L i j⟩

def Collinear (u v : ι → ℂ) := ∀ i j,u i * v j = u j * v i

theorem collinear_cancel (u v : ι → ℂ) {c : ℂ} (hc : c ≠ 0) :
    Collinear u (c • v) ↔ Collinear u v := by
  simp only [Collinear,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,mul_right_inj' hc]

theorem propagate (h : Holomorphic p t) (a : ι → R)
    (ha : ∀ᶠ z in generic n,∀ x,coords t x = z → Collinear (x ∘ a) (p x)) :
    ∀ x : Pt R,Collinear (x ∘ a) (p x) := by
  intro x
  obtain ⟨L⟩ := h x
  let z := coords t x
  obtain ⟨c,hc,he⟩ := L.realizes.self_of_nhds
  rw [L.u.center] at he
  rw [he,collinear_cancel _ _ hc]
  intro i j
  have ht (k l) : ContinuousAt (fun y => L.u.g y (a k) * L.field y l) z :=
    ((L.u.analytic _).mul (L.analytic _)).continuousAt
  have e := determine (ht i j) (ht j i) ha (by
    filter_upwards [L.realizes,L.u.right] with y hy he h
    obtain ⟨c,hc,hv⟩ := hy
    have hu := h _ he
    rw [hv,collinear_cancel _ _ hc] at hu
    exact hu i j)
  simpa only [z,L.u.center,comp_apply] using e

end SharpPeriods.HodgeCoordinates
