module

public import Mathlib.RingTheory.Smooth.Basic
public import PeriodSpread.Lifts

@[expose] public section

/-!
# Splitting the first infinitesimal neighborhood
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Infinitesimal correction from the inverse Jacobian
-/

section Jac

open MvPolynomial
open scoped Classical

namespace Affine

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] (P : Spread.Smooth K R)

abbrev Poly := MvPolynomial (Fin P.patch.m) K
abbrev equations := RingHom.ker P.patch.poly

abbrev eval : Poly P →ₐ[K] R where
  toRingHom := P.patch.poly
  commutes' := P.scalar

include P in
theorem finite : Algebra.FiniteType K R := Algebra.FiniteType.of_surjective (eval P) P.onto

def unitSpeed (i j : Fin P.patch.m) : R := if i=j then 1 else 0

def vector (i j : Fin P.patch.m) : Poly P := (P.onto (P.patch.speed (unitSpeed P i) j)).choose

def part (i : Fin P.patch.m) (p : Poly P) : Poly P := ∑ j, pderiv j p * vector P i j

theorem part_chart (i j : Fin P.patch.m) : P.patch.poly (part P i (P.patch.chart j)) = unitSpeed P i j := by
  have he (a) : P.patch.poly (vector P i a) = P.patch.speed (unitSpeed P i) a := (P.onto _).choose_spec
  simp only [part,map_sum,map_mul,he]
  exact P.patch.total_chart _ _

def change (p : Poly P) := ∑ i : P.slots, part P i.val p * P.patch.chart i.val

theorem add (p q : Poly P) : change P (p+q) = change P p + change P q := by
  simp only [change,part,map_add,add_mul,Finset.sum_add_distrib]

theorem product (p q : Poly P) : change P (p*q) = change P p*q + p*change P q := by
  have he (i) : part P i (p*q) = part P i p*q + p*part P i q := by
    simp only [part,pderiv_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [change,he,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem constant (a : K) : change P (C a) = 0 := by simp [change,part]

theorem marked (i : P.slots) : P.patch.chart i.val ∈ equations P := by
  rw [equations,P.equations.kernel]
  exact Ideal.subset_span ⟨i.val,i.2,rfl⟩

theorem moved (p : Poly P) : change P p ∈ equations P :=
  (equations P).sum_mem fun i _ => (equations P).mul_mem_left _ (marked P i)

end Affine

end Jac

/-!
## Splitting the first infinitesimal neighborhood
-/

section Split

open MvPolynomial
open scoped Classical

namespace Affine

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] (P : Spread.Smooth K R)

def quotient := Ideal.Quotient.mkₐ K ((equations P)^2)

theorem vanishes {u v : Poly P} (hu : u ∈ equations P) (hv : v ∈ equations P) : quotient P (u*v) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_two]
  exact Ideal.mul_mem_mul hu hv

def shift : Poly P →ₐ[K] Poly P ⧸ (equations P)^2 where
  toFun p := quotient P (p-change P p)
  map_add' a b := by rw [add,← map_add]; congr 1; ring
  map_zero' := by rw [show (0:Poly P) = C 0 from (map_zero _).symm,constant,sub_zero,map_zero,map_zero]
  map_one' := by rw [show (1:Poly P) = C 1 from (map_one _).symm,constant,sub_zero,map_one,map_one]
  map_mul' a b := by
    rw [product,← map_mul,show (a-change P a)*(b-change P b) =
      a*b-(change P a*b + a*change P b) + change P a * change P b by ring,map_add,
      vanishes P (moved P a) (moved P b),add_zero]
  commutes' a := by
    change quotient P (C a-change P (C a)) = _
    rw [constant,sub_zero]; exact (quotient P).commutes _

theorem moves (i : P.slots) : shift P (P.patch.chart i.val) = 0 := by
  change quotient P (_ - change P _) = 0
  rw [map_sub,sub_eq_zero,change,map_sum,Finset.sum_eq_single i]
  · have hi : part P i.val (P.patch.chart i.val)-1 ∈ equations P := by
      change P.patch.poly _ = 0
      rw [map_sub,part_chart,unitSpeed,ite_eq_left rfl,map_one,sub_self]
    have he := vanishes P hi (marked P i)
    rw [sub_mul,one_mul,map_sub,sub_eq_zero] at he
    exact he.symm
  · intro j _ hj
    have he : part P j.val (P.patch.chart i.val) ∈ equations P := by
      change P.patch.poly _ = 0
      rw [part_chart,unitSpeed,ite_eq_right (fun e => hj (Subtype.ext e))]
    exact vanishes P he (marked P j)
  simp

theorem kills : equations P ≤ RingHom.ker (shift P).toRingHom := by
  have he := P.equations.kernel
  refine le_trans he.le (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,hi,rfl⟩
  exact moves P ⟨i,hi⟩

def retract := (eval P).liftOfSurjective P.onto (shift P) (kills P)

theorem splits : (eval P).kerSquareLift.comp (retract P) = AlgHom.id K R := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨p,hp⟩ := P.onto x
  change eval P p = x at hp
  rw [← hp,AlgHom.comp_apply,retract,AlgHom.liftOfSurjective_apply]
  change P.patch.poly (p-change P p) = P.patch.poly p
  rw [map_sub,show P.patch.poly (change P p) = 0 from moved P p,sub_zero]

include P in
theorem smooth : Algebra.FormallySmooth K R := Algebra.FormallySmooth.of_split _ _ (splits P)

end Affine

end Split

end
end SharpPeriods.FormalComparison
