module

public import PeriodRelativeBettiRealization.Limit
public import PeriodGeometricPeriods.Image
public import PeriodAlgebraicBundleAction.Sheaf

@[expose] public section

/-!
# Smooth left differential modules realizing rational perverse pair cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (d : ℤ)

def bound := (bounded P.p P.i).choose

theorem boundedBy : RelativeBetti.Perverse.BoundedBy P.p P.i (bound P) := (bounded P.p P.i).choose_spec

/-- Perverse cohomology in degree `k+d` of the rational relative
derived direct image on the smooth stratum. -/
abbrev layer := (RelativeBetti.Perverse.rangeQ P.p P.i P.stable (boundedBy P)).image d (P.degree+d)

abbrev source := (RelativeBetti.Perverse.derivedExtension _).obj (layer P d)

/-- Extend rational coefficients and use the single-stratum
t-structure to recover the ordinary complex cohomology sheaf. -/
def bridge : source P d ≅ (shiftFunctor _ d).obj (DerivedCategory.Q.obj (HodgeSheaf.placed 0 P.cohom)) :=
  RelativeBetti.Perverse.extension d P.p P.i P.stable (boundedBy P) P.degree ≪≫
    (RelativeBetti.Perverse.rangeC P.p P.i P.stable (boundedBy P)).degree d P.degree ≪≫
    (shiftFunctor _ d).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app P.cohom)

section

variable {M : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (L : DModule M)

abbrev Comparison :=
  source P d ≅ (shiftFunctor _ d).obj (DerivedCategory.Q.obj (AnalyticDR.complex L.connection))

/-- The equivalence acts by composition with one fixed isomorphism
on the Betti side. It leaves the differential module unchanged. -/
def comparisons : Comparison P d L ≃ AnalyticDR.Realizes L.connection P.cohom d where
  toFun e := (bridge P d).symm ≪≫ e
  invFun e := bridge P d ≪≫ e
  left_inv e := by simp
  right_inv e := by simp

end

/-- A regular algebraic left differential module and its rational
Riemann–Hilbert comparison on the stratum. -/
structure Realization where
  M : S.left.Modules
  [free : SheafOfModules.IsLocallyFree M]
  [finite : SheafOfModules.IsFiniteType M]
  L : DModule M
  regular : RegularSingular L.connection
  comparison : Comparison P d L

attribute [instance] Realization.free Realization.finite

def coherent {M : S.left.Modules} [SheafOfModules.IsFinitePresentation M] (L : DModule M)
    (h : letI := AlgebraicBundleFree.coherent L.connection
         letI := AlgebraicBundleFree.finite_type M
         RegularSingular L.connection)
    (e : letI := AlgebraicBundleFree.coherent L.connection
         letI := AlgebraicBundleFree.finite_type M
         Comparison P d L) : Realization P d :=
  letI := AlgebraicBundleFree.coherent L.connection
  letI := AlgebraicBundleFree.finite_type M
  ⟨M,L,h,e⟩

variable {P d}

def Realization.image (E : Realization P d) : Image P :=
  ⟨E.M,E.L.connection,d,comparisons P d E.L E.comparison⟩

theorem Realization.recovers (E : Realization P d) :
    bridge P d ≪≫ E.image.comparison = E.comparison :=
  (comparisons P d E.L).left_inv _

/-- Conversely every regular shifted realization comes from
the left action of the full ring of differential operators. -/
theorem realizes (D : Image P) (hd : D.shift = d) (hr : RegularSingular D.F) :
    ∃ E : Realization P d, E.image = D := by
  obtain ⟨M,F,t,e⟩ := D
  change t = d at hd
  subst t
  change RegularSingular F at hr
  obtain ⟨L,rfl⟩ := show ∃ L : DModule M, L.connection = F from
    ⟨AlgebraicBundleAction.lift F,AlgebraicBundleAction.underlying F⟩
  refine ⟨⟨M,L,hr,(comparisons P d L).symm e⟩,?_⟩
  exact congrArg (fun a : AnalyticDR.Realizes L.connection P.cohom d =>
    (⟨M,L.connection,d,a⟩ : Image P)) ((comparisons P d L).apply_symm_apply e)

end SharpPeriods.PerversePeriods
