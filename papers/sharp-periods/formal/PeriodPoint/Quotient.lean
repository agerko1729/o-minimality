module

public import PeriodPoint.Component
public import PeriodPoint.Field

@[expose] public section

/-!
# Function field of an algebraic stratum
-/

namespace SharpPeriods.Point

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN.LN Boxes Descent AlgebraicChart Horizontal.Principal MvPolynomial
open scoped Classical

namespace Component

variable {n a : ℕ} {A : Affine n a} (T : Component A)

attribute [instance] Component.prime

abbrev R := CPoly (n+a) ⧸ T.ideal

abbrev K := FractionRing T.R

def pol : CPoly (n+a) →+* T.K := (algebraMap T.R T.K).comp (Ideal.Quotient.mk T.ideal)

theorem zero_iff (p : CPoly (n+a)) : T.pol p = 0 ↔ p ∈ T.ideal := by
  rw [pol,RingHom.comp_apply,IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]

theorem root {x : Space (n+a)} (hx : x ∈ A.part) : Root T.pol x :=
  fun p hp => (mem_iff A p).mp (T.points ((T.zero_iff p).mp hp)) x hx

def ground := T.pol.comp (params A)

theorem injective : Function.Injective T.ground := by
  intro x y he
  apply sub_eq_zero.mp
  apply independent A T.nonempty
  apply T.points
  apply (T.zero_iff _).mp
  change T.ground (x-y) = 0
  rw [map_sub,he,sub_self]

instance algebra : Algebra (FunctionField n) T.K := (IsFractionRing.lift T.injective).toAlgebra

theorem lift_poly (p : CPoly n) : algebraMap (FunctionField n) T.K (polyMap n p) = T.pol (params A p) :=
  IsFractionRing.lift_algebraMap T.injective p

theorem fractions (x : T.K) : ∃ f : Fraction (n+a), Represents T.pol f x ∧ T.pol f.den ≠ 0 := by
  obtain ⟨b,c,hc,he⟩ := IsFractionRing.div_surjective T.R x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective c
  have hq : T.pol q ≠ 0 := by
    change algebraMap T.R T.K (Ideal.Quotient.mk T.ideal q) ≠ 0
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero hc)
  refine ⟨⟨p,q⟩,?_,hq⟩
  exact ((div_eq_iff hq).mp he).trans (mul_comm ..)

def coordinates : Coordinates T.K A where
  pol := T.pol
  constants z := by
    change T.pol (C z) = algebraMap (FunctionField n) T.K (polyMap n (C z))
    rw [T.lift_poly]; simp [params]
  params i := by
    change _ = algebraMap (FunctionField n) T.K (polyMap n (X i))
    rw [T.lift_poly]; simp [params]
  equations i := (T.zero_iff _).mpr (T.equations i)
  points _ hx := T.root hx
  generates := T.fractions

instance finite : Module.Finite (FunctionField n) T.K := T.coordinates.finite T.nonempty

def frame : Descent.Basis (FunctionField n) T.K (Module.finrank (FunctionField n) T.K) :=
  (Module.finBasis (FunctionField n) T.K).equivFun

end Component

end
end SharpPeriods.Point
