module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import PeriodSpecializationCycles.Theorem

@[expose] public section

/-!
# Ordinary kernels and cokernels from the exactness of the realization
-/

namespace SharpPeriods.SpecializationCategory

open CategoryTheory Limits SpecializationModules SpecializationCycles SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Realizing an abelian category by algebraic differential modules
-/

section Category

/-- Only the differential-module realization on an affine chart.
The objects and arrows may carry additional structures. -/
structure Realization (A : Type) [CommRing A] [Algebra ℂ A] where
  objects : Type 1
  [category : Category.{0} objects]
  [abelian : Abelian objects]
  fiber : objects ⥤ ModuleCat.{0} A
  [additive : fiber.Additive]
  [limits : PreservesFiniteLimits fiber]
  [colimits : PreservesFiniteColimits fiber]
  connection : ∀ P, FormalConnection.Flat A (fiber.obj P)
  horizontal : ∀ {P Q} (f : P ⟶ Q) d x,
    (fiber.map f).hom ((connection P).apply d x) = (connection Q).apply d ((fiber.map f).hom x)

attribute [instance] Realization.category Realization.abelian Realization.additive
  Realization.limits Realization.colimits

namespace Realization
variable {A : Type} [CommRing A] [Algebra ℂ A] (C : Realization A) {P Q : C.objects}

def underlying (P : C.objects) : Differential A where
  sections := C.fiber.obj P
  connection := C.connection P

def arrow (f : P ⟶ Q) : SpecializationCycles.Arrow (C.underlying P) (C.underlying Q) where
  map := (C.fiber.map f).hom
  horizontal := C.horizontal f

end Realization

end Category

/-!
## Ordinary kernels and cokernels from the exactness of the realization
-/

section Exact

namespace Realization

variable {A : Type} [CommRing A] [Algebra ℂ A] (C : Realization A) {P Q : C.objects} (f : P ⟶ Q)

def ker : Kernel (C.arrow f).map (C.underlying (kernel f)) where
  i := C.arrow (kernel.ι f)
  injective := (ModuleCat.mono_iff_injective _).mp (C.fiber.map_mono (kernel.ι f))
  range := by
    have h := (ShortComplex.exact_kernel f).map C.fiber
    exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp h

def coker : Cokernel (C.arrow f).map (C.underlying (cokernel f)) where
  p := C.arrow (cokernel.π f)
  surjective := (ModuleCat.epi_iff_surjective _).mp (C.fiber.map_epi (cokernel.π f))
  kernel := by
    have h := (ShortComplex.exact_cokernel f).map C.fiber
    exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp h).symm

end Realization

end Exact

end
end SharpPeriods.SpecializationCategory
