module

public import Speissegger.CycleQuestion
public import Speissegger.FamilyAnswer
public import Speissegger.SphereCycles

@[expose] public section

/-! # The same degree bound for the original and compactified field -/

noncomputable section
open Set DulacOmin
namespace Speissegger.CycleQuestion
open Question
open FamilyQuestion (Coeff)

set_option autoImplicit false

variable {k : ℕ}

def trim (k : ℕ) : Coeff k →L[ℝ] Coeff k :=
  ContinuousLinearMap.pi (fun i => if i.1.val+i.2.val ≤ k then ContinuousLinearMap.proj i else 0)

theorem trim_value (c : Coeff k) (i : Fin (k+1) × Fin (k+1)) :
    trim k c i = if i.1.val+i.2.val ≤ k then c i else 0 := by
  by_cases h : i.1.val+i.2.val ≤ k <;> simp [trim,h]

theorem trim_eq (c : Coeff k) (z : Plane) :
    homogeneous c (z,1) = FamilyQuestion.evaluate (trim k c) z := by
  simp only [homogeneous,terms,Finset.sum_filter,one_pow,mul_one,FamilyQuestion.evaluate,trim_value,ite_mul,zero_mul]

theorem plane_eq (a : Data k) (z : Plane) :
    plane k (a,z) = coefficientField k ((trim k a.1,trim k a.2),z) := by
  exact Prod.ext (trim_eq _ _) (trim_eq _ _)

theorem polynomial_family (k : ℕ) : PolynomialFamily k (plane k) :=
  fun a => ⟨(trim k a.1,trim k a.2),funext (plane_eq a)⟩

theorem polynomial_map (k : ℕ) : DefMap sourceAtoms univ (plane k) := by
  let w := DefMap.var (T := sourceAtoms) (X := Data k × Plane)
  have he := (((w.fst.fst.apply (trim k)).pair (w.fst.snd.apply (trim k))).pair w.snd).map
    (coefficientField_definable k)
  exact he.congr (fun w _ => (plane_eq w.1 w.2).symm)

theorem polynomial_regular (k : ℕ) (a : Data k) : ContDiff ℝ 1 (Frechet.field (plane k) a) :=
  contDiff_iff_contDiffAt.mpr fun z => ((polynomial_family k).analytic a z (mem_univ _)).contDiffAt

theorem compactified_eq (k : ℕ) : compactified k = Sphere.Poincare.field k := rfl

theorem polynomial_represents {P Q : Dulac.Poly} (hp : P.totalDegree ≤ k) (hq : Q.totalDegree ≤ k) :
    ∃ a : Data k, (fun z => plane k (a,z)) = Dulac.field P Q :=
  Sphere.Poincare.represent_field hp hq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C : Set E}

theorem orbit_iff : Orbit univ X C ↔ Dulac.IsPeriodicOrbit X C :=
  ⟨And.left,fun h => ⟨h,subset_univ _⟩⟩

theorem limit_iff : LimitCycle univ X C ↔ Dulac.IsLimitCycle X C := by
  simp only [LimitCycle,orbit_iff,Dulac.IsLimitCycle]

theorem sphere_orbit {X : Space → Space} {C : Set Space} :
    Orbit sphere X C ↔ SphereCycles.Orbit X C := Iff.rfl

theorem sphere_limit {X : Space → Space} {C : Set Space} :
    LimitCycle sphere X C ↔ SphereCycles.Limit X C := Iff.rfl

end Speissegger.CycleQuestion
