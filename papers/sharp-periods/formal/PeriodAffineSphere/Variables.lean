module

public import PeriodSphere.Parameters
public import PeriodDeRham.Pullback

@[expose] public section

/-!
# Parameter and fiber coordinates in the affine algebra
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Sphere Sphere.Equations MvPolynomial
variable {a n q : ℕ} (P : System a n q)

abbrev K (a : ℕ) := SlotRing a

def parameter (i : Fin a) := algebraMap (K a) P.CoverRing (X i)
def y (i : Fin (n+1)) := algebraMap (SphereRing a n) P.CoverRing (yGen a n i)
def coordinates : Variable a n q → P.CoverRing := Sum.elim (Sum.elim (parameter P) (y P)) P.zGen

def denominator (j : Fin q) := algebraMap (SphereRing a n) P.CoverRing (P.baseDen j)
def weight := aeval (coordinates P) P.H

theorem sphere : ∑ i, y P i ^ 2 = 1 := by
  have he : (∑ i, yGen a n i ^ 2) = 1 := (sphere_solution _).mp (generators (sphereRel (K a) n))
  simpa only [y,map_sum,map_pow,map_one] using congrArg (algebraMap (SphereRing a n) P.CoverRing) he

theorem cover (j : Fin q) : P.zGen j ^ 2 * denominator P j = 1 := by
  unfold denominator
  rw [IsScalarTower.algebraMap_apply (SphereRing a n) P.OpenRing P.CoverRing]
  exact (diagonal_solution _ _).mp (generators (diagonal P.den)) j

theorem denom_eq (j : Fin q) : denominator P j = aeval (Sum.elim (parameter P) (y P)) (P.D j) := by
  let L := IsScalarTower.toAlgHom ℂ (SphereRing a n) P.CoverRing
  have he : L.comp (aeval (baseValue a n)) = aeval (Sum.elim (parameter P) (y P)) := by
    apply MvPolynomial.algHom_ext
    rintro (i|i) <;> simp only [AlgHom.comp_apply,aeval_X,baseValue,Sum.elim_inl,Sum.elim_inr]
    · exact (IsScalarTower.algebraMap_apply (K a) (SphereRing a n) P.CoverRing _).symm
    · rfl
  exact DFunLike.congr_fun he _

theorem agrees : coordinates P = P.asElement := by
  funext i
  rcases i with ((i|i)|i)
  · exact (IsScalarTower.algebraMap_apply (K a) (SphereRing a n) P.CoverRing _).trans
      (IsScalarTower.algebraMap_apply (SphereRing a n) P.OpenRing P.CoverRing _)
  · exact IsScalarTower.algebraMap_apply (SphereRing a n) P.OpenRing P.CoverRing _
  · rfl
end SharpPeriods.AlgSphere
