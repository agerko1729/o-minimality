module

public import PeriodRelativeBettiExact.Fiber

@[expose] public section

/-!
# Canonical differential-module lifts of rational cohomology operations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComparison HodgeBundles
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom] {M N : S.left.Modules}

section Detection

variable [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] {f g : M ⟶ N}

theorem detected (h : ∀ x : Schemes.Point S, Map.fiber f x = Map.fiber g x) : f = g := by
  apply RationalMorphism.Realizes.unique (e := Map.dual f) (fun _ a x _ w => (Map.eval f x a w).symm)
  intro U a x _ w
  apply (Map.eval g x a w).symm.trans
  exact LinearMap.congr_fun (LinearMap.congr_fun (h x).symm (sectionValue a x)) w

end Detection

omit [Smooth S.hom] in
theorem zero_map (x : Schemes.Point S) : Map.fiber (0 : M ⟶ N) x = 0 := by
  have h (a : AlgebraicBundle.Stalk.space M (Schemes.origin x)) :
      Map.stalk (0 : M ⟶ N) _ a = 0 := by
    obtain ⟨U,hx,v,rfl⟩ := M.presheaf.exists_germ_eq a
    exact (Map.germ (0 : M ⟶ N) _ hx v).trans (map_zero (AlgebraicBundle.Stalk.germ N _ hx))
  refine LinearMap.ext fun a => LinearMap.ext fun w => ?_
  have he : Map.dual (0 : M ⟶ N) x w = 0 := LinearMap.ext fun s => (congrArg w (h s)).trans (map_zero w)
  change a (Map.dual (0 : M ⟶ N) x w) = 0
  rw [he,map_zero]

namespace Position

variable (P : Position S) (h : Local.Stable P.space) (d : ℤ)
abbrev Module := PerversePeriods.Realization (P.pair h) d
abbrev vector (x : Schemes.Point S) := Cohomology (P.space.pair x) P.k
abbrev rat (x : Schemes.Point S) := Scalar.includeQ (P.space.pair x) P.k

end Position

namespace Operation

variable {P Q : Position S} (f : Operation P Q) {hp : Local.Stable P.space} {hq : Local.Stable Q.space}
  {d : ℤ} (A : P.Module hp d) (B : Q.Module hq d)

abbrev perverse := PerverseMorphisms.qMap (P.pair hp) (Q.pair hq) d (f.mapQ hp hq)

def lift : PerverseMorphisms.arrow A B :=
  (PerverseMorphisms.comparison A B f.perverse).choose

theorem compares : PerverseMorphisms.Compares A B (f.lift A B) f.perverse :=
  (PerverseMorphisms.comparison A B f.perverse).choose_spec.1

theorem unique (u : PerverseMorphisms.arrow A B) (h : PerverseMorphisms.Compares A B u f.perverse) :
    u = f.lift A B := (PerverseMorphisms.comparison A B f.perverse).choose_spec.2 u h

theorem linear : AlgebraicBundleAction.Linear B.L A.L (f.lift A B).val :=
  PerverseMorphisms.linear A B _

theorem computes (x : Schemes.Point S) (u : P.vector x →ₗ[ℂ] Q.vector x)
    (h : ∀ z, u (P.rat x z) = Q.rat x (f.fiber x z)) :
    PerverseMorphisms.onBetti A B (f.lift A B) x = u := by
  refine PerverseMorphisms.determines (f.mapQ hp hq) x
    (PerverseMorphisms.identifies A B (f.lift A B) _ x (f.compares A B)) ?_
  intro v
  have a : P.rat x (Coefficients.fiber (P.pair hp) x v) = (Coefficients.atFiber (P.pair hp) x v).val :=
    Coefficients.representative (P := P.pair hp) x v
  let w := PerverseMorphisms.onStalk (f.mapQ hp hq) x v
  have b : Q.rat x (Coefficients.fiber (Q.pair hq) x w) = (Coefficients.atFiber (Q.pair hq) x w).val :=
    Coefficients.representative (P := Q.pair hq) x w
  exact (congrArg u a.symm).trans ((h _).trans ((congrArg (Q.rat x) (f.reads hp hq x v).symm).trans b))

theorem square (x : Schemes.Point S) (u : P.vector x →ₗ[ℂ] Q.vector x)
    (h : ∀ z, u (P.rat x z) = Q.rat x (f.fiber x z)) (v : P.vector x) :
    Map.fiber (f.lift A B).val x (A.image.identify.toDR x v) = B.image.identify.toDR x (u v) :=
  (B.image.identify.toDR x).symm_apply_eq.mp (LinearMap.congr_fun (f.computes A B x u h) v)

end Operation

end SharpPeriods.RelativeBetti.LongExact
