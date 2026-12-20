module

public import PeriodRelativeBettiStrata.Equations
public import PeriodRelativeBettiStrata.Leading

@[expose] public section

/-!
# Finite algebraic tests controlling every admissible shear
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set MvPolynomial
open scoped Classical

variable {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

def spec (x : Pt R) : vars R m →+* Poly m := MvPolynomial.map x.toRingHom

theorem chart_eq (x : Pt R) (v : Space m) (p : vars R m) :
    chart x v p = MvPolynomial.eval v (spec x p) := (eval_map x.toRingHom v p).symm

theorem spec_degree (x : Pt R) (p : vars R m) : (spec x p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset x.toRingHom p)

theorem spec_homogeneous (x : Pt R) (p : vars R m) (k : ℕ) :
    spec x (homogeneousComponent k p) = homogeneousComponent k (spec x p) := by
  ext a
  by_cases he : a.degree = k <;> simp [spec,coeff_map,coeff_homogeneousComponent,he]

def testTop (v : Space m) (p : vars R m) (k : ℕ) :=
  MvPolynomial.eval (algebraMap ℂ R ∘ v) (homogeneousComponent k p)

theorem testTop_eq (x : Pt R) (v : Space m) (p : vars R m) (k : ℕ) :
    x (testTop v p k) = MvPolynomial.eval v (homogeneousComponent k (spec x p)) := by
  have e : x.toRingHom ∘ (algebraMap ℂ R ∘ v) = v := funext fun j => x.commutes (v j)
  rw [← spec_homogeneous]
  exact (map_eval x.toRingHom _ _).trans (congrArg (fun w => MvPolynomial.eval w _) e)

def profile (V : Finset (Space m)) (p : vars R m) : Finset R :=
  p.support.image (fun a => p.coeff a) ∪ V.biUnion (fun v => (Finset.Iic p.totalDegree).image (testTop v p))

variable {V : Finset (Space m)} {p : vars R m} {x y : Pt R} (h : Same (profile V p) x y)

include h in
theorem profile_support : (spec x p).support = (spec y p).support := by
  ext a
  by_cases ha : a ∈ p.support
  · have he := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    simp only [spec,mem_support_iff,coeff_map]
    exact not_congr he
  · exact iff_of_false (fun he => ha (support_map_subset _ _ he)) (fun he => ha (support_map_subset _ _ he))

include h in
theorem profile_degree : (spec x p).totalDegree = (spec y p).totalDegree := by
  unfold totalDegree
  rw [profile_support h]

include h in
theorem profile_zero : spec x p = 0 ↔ spec y p = 0 := by
  simp only [← support_eq_empty,profile_support h]

include h in
theorem profile_direction {v : Space m} (hv : v ∈ V) :
    MvPolynomial.eval v (topPart (spec x p)) = 0 ↔ MvPolynomial.eval v (topPart (spec y p)) = 0 := by
  unfold topPart
  rw [profile_degree h,← testTop_eq,← testTop_eq]
  exact h _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨v,hv,Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr (spec_degree _ _))⟩))

end SharpPeriods.RelativeBetti.Strata
