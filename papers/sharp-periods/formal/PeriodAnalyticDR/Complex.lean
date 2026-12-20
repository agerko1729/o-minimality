module

public import PeriodAnalyticDR.One
public import PeriodHodgeSheaf.Leading

@[expose] public section

/-!
# The de Rham complex of a flat algebraic bundle
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

open scoped ZeroObject
variable (F)

def term : ℤ → Sheaves X
  | .ofNat k => Ω F k
  | .negSucc _ => 0

def arrow : (i : ℤ) → term F i ⟶ term F (i+1)
  | .ofNat k => d F k
  | .negSucc _ => 0

theorem arrow_sq (i : ℤ) : arrow F i ≫ arrow F (i+1) = 0 := by
  cases i with
  | ofNat k => exact square F k
  | negSucc k => exact zero_comp

/-- The unshifted analytic de Rham complex of the algebraic
connection on the complex points of a smooth stratum. -/
def complex : CochainComplex (Sheaves X) ℤ :=
  CochainComplex.of (term F) (arrow F) (arrow_sq F)

theorem complex_d (i : ℤ) : (complex F).d i (i+1) = arrow F i :=
  CochainComplex.of_d _ _ _

/-- The full complex has the required zero and one forms.
The incoming differential vanishes even in dimension zero. -/
def leading : Leading F (complex F) 0 where
  before := by
    have h : IsZero ((complex F).X (0 - 1)) := by
      rw [zero_sub]
      exact isZero_zero _
    exact h.eq_of_src _ _
  zeroForms := (scalarIso F).symm
  oneForms := evaluate F
  faithful := inferInstanceAs (Mono (evaluate F))
  comm := by
    rw [complex_d]
    change d F 0 ≫ evaluate F = (scalarIso F).inv ≫ nabla F
    rw [← comm, Iso.inv_hom_id_assoc]

def homology : (complex F).homology 0 ≅ (HodgeSheaf.solutions F).sheaf := (leading F).homology

end SharpPeriods.AnalyticDR
