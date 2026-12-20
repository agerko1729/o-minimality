module

public import PeriodRelativeBetti.Universal

@[expose] public section

/-!
# The flat lattice is integral relative singular cohomology modulo torsion
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory Set Module Cycles.Transport

variable (P : TopPair.{0}) (k : ℕ)

def integralClass (z : cohom ℤ P k) : HZ P k →+ ℤ := (evaluate ℤ P k z).toAddMonoidHom

def complexClass (z : cohom ℤ P k) : Cohomology P k :=
  (exists_lift P k C ((Int.castAddHom ℂ).comp (integralClass P k z))).choose

/-- Evaluation uniquely specifies the coefficient map into complex cohomology. -/
theorem complexClass_eval (z : cohom ℤ P k) (x : HZ P k) :
    complexClass P k z (inc P k x) = (integralClass P k z x : ℂ) :=
  (exists_lift P k C ((Int.castAddHom ℂ).comp (integralClass P k z))).choose_spec x

def includeClass : cohom ℤ P k →+ Cohomology P k where
  toFun := complexClass P k
  map_zero' := by
    apply ext P k C
    intro x
    rw [complexClass_eval]
    simp only [integralClass,map_zero]
    exact Int.cast_zero
  map_add' u v := by
    apply ext P k C
    intro x
    rw [LinearMap.add_apply,complexClass_eval,complexClass_eval,complexClass_eval]
    simp only [integralClass,map_add]
    exact Int.cast_add _ _

theorem include_eval (z : cohom ℤ P k) (x : HZ P k) :
    includeClass P k z (inc P k x) = (integralClass P k z x : ℂ) := complexClass_eval P k z x

theorem include_natural {Q : TopPair.{0}} (f : P ⟶ Q) (z : cohom ℤ Q k) :
    includeClass P k (HomologicalComplex.homologyMap ((cochainFunctor ℤ).map f.op) k z) =
      pull k f (includeClass Q k z) := by
  apply ext P k C
  intro x
  change _ = includeClass Q k z ((singular k).map f (inc P k x))
  rw [← inc_natural,include_eval,include_eval]
  exact congrArg (fun t : ℤ => (t : ℂ)) (Kronecker.evaluate_natural _ ((chainFunctor ℤ).map f) k z x)

theorem image_lattice : range (includeClass P k) = lattice P k := by
  ext u
  constructor
  · rintro ⟨z,rfl⟩ x
    exact ⟨_,(include_eval P k z x).symm⟩
  intro hu
  choose v hv using hu
  let b : HZ P k →+ ℤ := {
    toFun := v
    map_zero' := by
      apply Int.cast_injective (α := ℂ)
      simp [hv]
    map_add' x y := by
      apply Int.cast_injective (α := ℂ)
      simp [hv] }
  obtain ⟨z,hz⟩ := integral_surj P k (asLinear b)
  refine ⟨z,ext P k C fun x => ?_⟩
  rw [include_eval,show integralClass P k z x = v x from LinearMap.congr_fun hz x,hv]

theorem kernel [Module.Finite ℤ (HZ P (k-1))] (z : cohom ℤ P k) :
    includeClass P k z = 0 ↔ z ∈ Submodule.torsion ℤ (cohom ℤ P k) := by
  rw [← integral_kernel]
  constructor
  · intro hz
    refine LinearMap.ext fun (x : HZ P k) => ?_
    apply Int.cast_eq_zero (α := ℂ) |>.mp
    change (integralClass P k z x : ℂ) = 0
    rw [← include_eval,hz]
    rfl
  · intro hz
    apply ext P k C
    intro x
    rw [include_eval,show integralClass P k z x = 0 from LinearMap.congr_fun hz x,Int.cast_zero]
    rfl

def coefficientClass : cohom ℤ P k →+ cohom ℂ P k :=
  (identify P k).symm.toLinearMap.toAddMonoidHom.comp (includeClass P k)

theorem cohomology_lattice : (identify P k) '' range (coefficientClass P k) = lattice P k := by
  rw [← image_lattice,← range_comp]
  exact congrArg range (funext fun z => (identify P k).apply_symm_apply _)

theorem torsion_kernel [Module.Finite ℤ (HZ P (k-1))] (z : cohom ℤ P k) :
    coefficientClass P k z = 0 ↔ z ∈ Submodule.torsion ℤ (cohom ℤ P k) :=
  ((identify P k).symm.map_eq_zero_iff).trans (kernel P k z)

end SharpPeriods.RelativeBetti
