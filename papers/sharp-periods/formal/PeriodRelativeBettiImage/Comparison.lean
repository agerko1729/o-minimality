module

public import PeriodRelativeBettiImage.Flasque
public import PeriodRelativeBettiImage.LocalZero
public import PeriodRelativeBettiImage.Quasi
public import PeriodRelativeBettiImage.Lift

@[expose] public section

/-!
# Comparison on every open between ordinary and sheafified cochains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopologicalSpace

variable {X S : TopCat.{0}} [RegularSpace X] [HereditarilyLindelofSpace X] (Z : Set X)

/-- In each degree the section comparison is onto. In positive
degrees its kernel is exact by subdivision, and in degree zero
the kernel already vanishes. -/
theorem sections_quasi (U : Opens X) : QuasiIso ((on U).map (into (pre Z))) :=
  kernel_quasi _ (fun n => sections_onto Z n U) (local_injective Z)
    (fun _ => local_primitive Z)

def comparisonMap (p : X ⟶ S) :
    (sheafN S).obj ((directN p).obj (pre Z)) ⟶ (DerivedImage.onNat p).obj (resolved Z) :=
  lift (directMap p (into (pre Z)))

instance comparison_quasi (p : X ⟶ S) : QuasiIso (comparisonMap Z p) :=
  quasi_direct p _ (sections_quasi Z)

end SharpPeriods.RelativeBetti.Image
