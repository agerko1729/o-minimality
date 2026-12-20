module

public import PeriodHodgeCurves.Matrix
public import PeriodHodgeCurves.Projective

@[expose] public section

/-!
# Testing ratios on the individual sheets after finite ramification
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open RationalEtale RationalFunctions HodgeCoordinates
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  {ι : Type} (p : Pt R → ι → ℂ)

variable (T : Table t) (γ : ℂ → V n)

/-- Meromorphic coordinates for the sheets over a punctured curve
after a positive ramification. Only the algebra basis is tested. -/
structure Sheets where
  e : ℕ
  pos : 0 < e
  x : ℂ → Fin T.m → Pt R
  lifts : ∀ᶠ z in 𝓝[≠] 0,γ (z^e) ∈ principal T.H ∧
    (∀ i,coords t (x z i) = γ (z^e)) ∧ (T.mat (x z)).det ≠ 0
  regular : ∀ i j,MeromorphicAt (fun z => x z i (T.b j)) 0

variable {T γ} (D : Sheets T γ)

theorem sheets (f : Pt R → ℂ) :
    (∀ i,MeromorphicAt (fun z => T.coeff f (γ z) i) 0) ↔
      ∀ i,MeromorphicAt (fun z => f (D.x z i)) 0 := by
  let u := fun z => T.coeff f (γ (z^D.e))
  let g := fun z i => f (D.x z i)
  have he : ∀ᶠ z in 𝓝[≠] 0,(T.mat (D.x z)).det ≠ 0 ∧ (T.mat (D.x z)).mulVec (u z) = g z := by
    filter_upwards [D.lifts] with z h
    refine ⟨h.2.2,funext fun i => ?_⟩
    change (∑ j,D.x z i (T.b j) * T.coeff f (γ (z^D.e)) j) = f (D.x z i)
    rw [← T.represents f h.1 _ (h.2.1 i)]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine Iff.trans ?_ (matrix (M:=fun z => T.mat (D.x z)) (f:=g) (u:=u) D.regular he)
  exact forall_congr' fun i => (power (f:=fun z => T.coeff f (γ z) i) D.pos).symm

end SharpPeriods.HodgeCurves
