module

public import PeriodRelativeBettiBaseChange.Evaluation

@[expose] public section

/-!
# The original rational and integral fibers in any regular realization
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace LongExact Schemes Opposite
open scoped Schemes Geometric AlgebraicGeometry TensorProduct
attribute [local instance] HasDerivedCategory.standard

namespace Regular
variable {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
  {A : Node S} {u : T ⟶ S} {hg : Local.Stable (A.change u).space} {k : ℕ} {d : ℤ}
  (D : represented A u hg k d) (x : Point T)

theorem bijective (h : Computes A u) : IsIso (atFiber (pos A k) u x) :=
  ((unit (pos A k) _).symm ≪≫ @asIso _ _ _ _ _ (h k x) ≪≫ (unit (target (pos A k) u) x)).isIso_hom

def scale (h : Computes A u) : ℂ ⊗[ℚ] rationalStalk (A := A) (u := u) (k := k) x ≃ₗ[ℂ] HodgeComparison.Fibre D.M x :=
  (LinearEquiv.baseChange ℚ ℂ _ _ (@asIso _ _ _ _ _ (bijective (k := k) x h)).toLinearEquiv).trans (Coefficients.extension D.image x)

theorem scaled (h : Computes A u) (c : ℂ) (v : rationalStalk (A := A) (u := u) (k := k) x) :
    scale D x h (c ⊗ₜ v) = c • toDR D x v := by
  let e := (@asIso _ _ _ _ _ (bijective (k := k) x h)).toLinearEquiv
  have he := LinearEquiv.baseChange_tmul ℚ ℂ _ _ (e := e) c v
  exact (congrArg (Coefficients.extension D.image x) he).trans
    (LinearMap.liftBaseChange_tmul ℂ (Coefficients.toDR D.image x) c (e v))

theorem rational (h : Computes A u) :
    Function.Injective (toDR D x) ∧ Set.range (toDR D x) = MixedComparison.rational D.image x := by
  have hh := (ConcreteCategory.isIso_iff_bijective _).mp (bijective (k := k) x h)
  exact ⟨(Coefficients.injective D.image x).comp hh.1,(hh.2.range_comp _).trans (Coefficients.rational_range D.image x)⟩

abbrev integers := cohom ℤ (A.space.pair (along u x)) k

def changeZ : integers (A := A) (u := u) (k := k) x ≅ cohom ℤ ((A.change u).space.pair x) k :=
  (cochainFunctor ℤ ⋙ HomologicalComplex.homologyFunctor _ _ k).mapIso (BaseChange.comparison (pos A k) u x).op

def integral : integers (A := A) (u := u) (k := k) x →+ HodgeComparison.Fibre D.M x :=
  (Coefficients.fromIntegers D.image x).comp (changeZ x).hom.hom.toAddMonoidHom

theorem integral_computes (v : integers (A := A) (u := u) (k := k) x) :
    integral D x v = D.image.identify.toDR x
      (RelativeBetti.pull k (BaseChange.comparison (pos A k) u x).hom (includeClass _ _ v)) :=
  congrArg (D.image.identify.toDR x) (include_natural _ _ _ v)

theorem integral_range : Set.range (integral D x) = MixedComparison.integral D.image x :=
  ((changeZ (A := A) (u := u) (k := k) x).toLinearEquiv.surjective.range_comp _).trans
    (Coefficients.integral_range D.image x)

theorem integral_kernel (v : integers (A := A) (u := u) (k := k) x) :
    integral D x v = 0 ↔ v ∈ Submodule.torsion ℤ (integers (A := A) (u := u) (k := k) x) := by
  let _ := finite_fibers A.p A.i (k-1) (along u x)
  let e := ((Cycles.Transport.singular k).mapIso (BaseChange.comparison (pos A k) u x)).toLinearEquiv.dualMap
  rw [integral_computes]
  change D.image.identify.toDR x (e (includeClass _ _ v)) = 0 ↔ _
  erw [map_eq_zero_iff _ (D.image.identify.toDR x).injective,map_eq_zero_iff _ e.injective]
  exact kernel _ _ _

end Regular

end SharpPeriods.RelativeBetti.BaseChange
