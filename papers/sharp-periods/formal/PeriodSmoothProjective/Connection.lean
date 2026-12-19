module

public import PeriodSmoothProjective.Intersections
public import PeriodPoint.Theorem

@[expose] public section

/-!
# Projective Gauss–Manin equations and period branches on an algebraic patch
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj

open scoped BigOperators

open MvPolynomial

/-!
## Gauss–Manin finiteness and global nilpotence for smooth projective coordinate rings
-/

section GaussManin

open Koszul SharpPeriods.Lattice Descent Horizontal.Principal

open scoped Classical

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
  {p : ι → R} (h : Smooth K p)

def chooseCover := (cover_exists p h).some

/-- The Čech–de Rham family on the homogeneous principal opens
constructed from smoothness. -/
def cech := family (chooseCover h).smooth

variable {n : ℕ} {D : Calculus K (Fin n)} (hD : Spread.Commuting D)

theorem origin : Proper.Origin ((cech h).connection hD) :=
  standard_origin (chooseCover h).new (chooseCover h).smooth hD

theorem finite [CharZero K] : Module.Finite K ((cech h).absolute hD).groups.Cohomology :=
  (atlas (chooseCover h).smooth).finite hD

variable {M : Type} [AddCommGroup M] [Module K M] {B : Connection D M}

theorem subquotient (s : Gauss.Subquotient ((cech h).connection hD) B) : Proper.Origin B :=
  (atlas (chooseCover h).smooth).origin hD s

theorem arithmetic [Algebra (FunctionField n) K] {d r : ℕ} (F : Descent.Basis (FunctionField n) K d)
    (he : Extends D Horizontal.Principal.ordinary) (E : Descent.Basis K M r)
    (s : Gauss.Subquotient ((cech h).connection hD) B) : B.Arithmetic E :=
  (subquotient h hD s).arithmetic F he E

end GaussManin

/-!
## Regular equations and unrestricted period branches from projective smoothness
-/

section Periods

open AlgebraicChart Boxes Koszul Descent Horizontal.Principal

variable {n a r : ℕ} {A : Affine n a} (T : Point.Component A)
  {ι B : Type} [LinearOrder ι] [Fintype ι] [CommRing B] [Algebra T.K B] {p : ι → B}
  (h : Smooth T.K p) (hs : General.Semialgebraic A)

include hs in
/-- A rational matrix on the entire patch can be checked against a
reduction of relative cocycles at the generic point. -/
theorem periods (P : Point.Equation A r) (Z : Point.Reduction (cech h) T.commutes (P.atPoint T)) :
    General.Admissible A P.localMatrix ∧ GraphsOn A P.localMatrix 1 := by
  have he : P.Reduces T := ⟨(chooseCover h).Dim,inferInstance,inferInstance,
    fun i => ↥(Proj.chart T.K (chooseCover h).new i),inferInstance,inferInstance,cech h,
    ⟨atlas (chooseCover h).smooth⟩,⟨Z⟩⟩
  have ht := P.admissible T hs he
  exact ⟨ht,ht.unrestricted⟩

variable {M : Type} [AddCommGroup M] [Module T.K M] (D : Connection T.D M)

include hs in
/-- On a nonempty principal open the finite frame and regular
matrix for every differential subquotient are automatic. -/
theorem equation (s : Gauss.Subquotient ((cech h).connection T.commutes) D) :
    ∃ (m : ℕ) (F : Descent.Basis T.K M m) (q : CPoly n) (P : Point.Equation (Point.away A q) m),
      q ≠ 0 ∧ (Point.away A q).part.Nonempty ∧
        (∀ i j k, Represents T.pol (P.map i j k) (D.matrix F i j k)) ∧
          General.Admissible (Point.away A q) P.localMatrix :=
  Point.proper_equation T D hs (subquotient h T.commutes s)

end Periods

end SharpPeriods.SmoothProj
