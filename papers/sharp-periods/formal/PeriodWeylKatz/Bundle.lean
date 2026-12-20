module

public import PeriodWeylKatz.Criterion
public import PeriodAlgebraicBundle

@[expose] public section

/-!
# Global nilpotence at the function fields of a smooth base
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Arithmetic SpecializationCenter AlgebraicBundleGrowth


namespace Bundle

open AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M : X.left.Modules}
  [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (F : AlgebraicBundle.Connection M)

/-- Global nilpotence is tested only at the generic points
of smooth coordinate charts. No pole or monodromy data appear. -/
def Global : Prop :=
  ∀ (C : AlgebraicBundle.Chart M) (s : C.Pieces), Mixed.Global (C.differential F s)

theorem geometric (h : AlgebraicBundle.Origin F) : Global F := by
  intro C s
  let T := C.generic s
  exact (AlgebraicBundle.Origin.at_generic F h C s (C.function_field s)).global T.frame T.extension_rule

theorem weyl (h : ∀ (C : AlgebraicBundle.Chart M) (s : C.Pieces),
    Origin (C.differential F s)) : Global F := by
  intro C s
  let T := C.generic s
  let E := ((C.origin s).basis C (C.center s)).equivFun
  exact ⟨_, E, (h C s).arithmetic E T.frame T.extension_rule⟩

theorem Global.frames (h : Global F) : AlgebraicBundle.DefinableFrames F := by
  intro C s
  let T := C.generic s
  let E := ((C.origin s).basis C (C.center s)).equivFun
  have e := (h C s).arithmetic T.frame T.extension_rule E
  exact General.Admissible.unrestricted ⟨C.part_signs s,
    (C.system F s).intrinsic T _ E (C.matrix_differential F s) e⟩

end Bundle

end SharpPeriods.WeylKatz
