module

public import PeriodRelativeBettiStrata.Shear
public import PeriodRelativeBettiStrata.Cardinal

@[expose] public section

/-!
# Transport on the lower-dimensional parameter space of a shear
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval Motion
open scoped Classical AffineRings

variable {R B : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

def Moves [TopologicalSpace B] (s : Finset (vars R m)) (a : B × I → Pt R) (F : Action (B × I) (Space m)) :=
  (∀ b, F.e (b,0) = Equiv.refl _) ∧ ∀ b t z, Same s (chart (a (b,0)) z) (chart (a (b,t)) (F.e (b,t) z))

def Controls (T : Finset R) (s : Finset (vars R m)) :=
  ∀ (B : Type) [MetricSpace B] (a : B × I → Pt R), Continuous a →
    (∀ x y, Same T (a x) (a y)) → ∃ F, Moves s a F

variable (s : Finset (vars R (m+1))) (u : Space (m+1))

def product := ∏ p ∈ s, shear u p

def cuts [Algebra.FiniteType ℂ R] : Finset (vars R m) :=
  letI : Algebra.FiniteType ℂ (vars R m) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  (root_tests (product s u)).choose

def swap (p : (B × I) × Space m) : (B × Space m) × I := ((p.1.1,p.2),p.1.2)
def unswap (p : (B × Space m) × I) : (B × I) × Space m := ((p.1.1,p.2),p.1.2)

variable [MetricSpace B] (a : B × I → Pt R) (F : Action (B × I) (Space m))

theorem continuous_swap : Continuous (swap (B := B) (m := m)) := by unfold swap;fun_prop

theorem continuous_unswap : Continuous (unswap (B := B) (m := m)) := by unfold unswap;fun_prop

def position (p : (B × Space m) × I) := chart (a (unswap p).1) (F.e (unswap p).1 (unswap p).2)

theorem continuous_position (ha : Continuous a) : Continuous (position a F) :=
  continuous_chart (ha.comp (continuous_fst.comp continuous_unswap)) (F.forward.comp continuous_unswap)

def familyOf (p : vars R (m+1)) (z : (B × Space m) × I) := (shear u p).map (position a F z).toRingHom

theorem continuous_coeff (ha : Continuous a) (p : vars R (m+1)) (j : ℕ) :
    Continuous (fun z => (familyOf u a F p z).coeff j) := by
  simp only [familyOf,Polynomial.coeff_map]
  exact (AffineRings.continuous_eval _).comp (continuous_position a F ha)

theorem combined_eq (z : (B × Space m) × I) :
    combined s (familyOf u a F) z = (product s u).map (position a F z).toRingHom :=
  (map_prod (Polynomial.mapRingHom (position a F z).toRingHom) (fun p => shear u p) s).symm

/-- Chevalley tests on the lower-dimensional projection keep
the number of distinct univariate roots constant along each path. -/
theorem constant_count [Algebra.FiniteType ℂ R] (h : Moves (cuts s u) a F)
    (hn : ∀ p ∈ s, ∀ z, familyOf u a F p z ≠ 0) :
    ConstantCount (fun z => roots (combined s (familyOf u a F) z)) := by
  let _ : Algebra.FiniteType ℂ (vars R m) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have ne (z) : (product s u).map (position a F z).toRingHom ≠ 0 := by
    rw [← combined_eq]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => hn p hp z
  intro b t
  have he : Same (cuts s u) (position a F (b,0)) (position a F (b,t)) := by
    simp only [position,unswap,h.1,Equiv.refl_apply]
    exact h.2 _ _ _
  unfold count
  simp only [combined_eq]
  exact (root_tests (product s u)).choose_spec _ _ he.symm (ne _) (ne _)

end SharpPeriods.RelativeBetti.Strata
