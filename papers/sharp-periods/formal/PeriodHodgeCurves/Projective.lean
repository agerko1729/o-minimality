module

public import PeriodHodgeCurves.Boundary

@[expose] public section

/-!
# A meromorphic test for regularity of a holomorphic projective field
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open RationalEtale RationalFunctions HodgeCoordinates
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  {ι : Type} (p : Pt R → ι → ℂ)

/-- Over the principal open where the étale table is valid, interpolate
each projective ratio in the finite algebra basis. Only the boundary
behavior of the resulting scalar functions is tested. -/
def Extends (T : Table t) := ∀ i j k,Boundary T.H (fun y => T.coeff (ratio p i j) y k)

theorem extend {E : AffineRings.Affine R} (hd : Defined p E) (ha : Holomorphic p t) (T : Table t) :
    Extends p T := fun i j k => necessary ((hd i j).coeff T k) (coeff T (ratios p ha i j) k)

theorem numerators [Fintype ι] (h : Holomorphic p t) (T : Table t) (u : Extends p T) (j : ι) :
    ∃ (q : Poly n) (a : ι → R),q ≠ 0 ∧ HodgeCoordinates.Field p t j q a := by
  let g := fun i => ratio p i j
  let v := fun (p : ι × Fin T.m) y => T.coeff (g p.1) y p.2
  have hv (k) : Fraction (v k) := fraction T.ne (coeff T (ratios p h k.1 j) k.2) (u k.1 j k.2)
  obtain ⟨q,A,hq,hv⟩ := clear v hv
  refine ⟨q,fun i => ∑ j,read t (A (i,j)) * T.b j,hq,?_⟩
  filter_upwards [hv,principal_eval _ _ T.ne] with z hz hy x hx i
  rw [← T.represents (ratio p i j) hy x hx,Table.expansion,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,map_mul,RationalEtale.value,RationalEtale.value,hx]
  exact congrArg (· * x (T.b j)) (hz (i,j))

theorem regular [Algebra.Smooth ℂ R] [Fintype ι] {d : Fin n → Derivation ℂ R R}
    (ht : Variation.Coordinates t d) (h : Holomorphic p t) (T : Table t) (u : Extends p T) : Regular p := by
  intro x j hj
  obtain ⟨q,a,hq,he⟩ := numerators p h T u j
  obtain ⟨L⟩ := h x
  have hi (i) : ∃ c e : R,x e ≠ 0 ∧ e * a i = read t q * c :=
    division L.u ht ((L.analytic i).div (L.analytic j) (nonzero p L hj)) (comparison p h he L hj i)
  obtain ⟨e,b,hv,hb⟩ := denominators hi
  obtain ⟨hc,hb⟩ := cancel p h hq he hb
  exact ⟨b,by rwa [hb x hj],hc⟩

end SharpPeriods.HodgeCurves
