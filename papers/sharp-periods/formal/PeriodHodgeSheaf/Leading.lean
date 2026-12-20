module

public import PeriodHodgeSheaf.Kernel
public import Mathlib.Algebra.Homology.SingleHomology

@[expose] public section

/-!
# Lowest cohomology of a shifted analytic de Rham complex
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)

variable (K : CochainComplex (Sheaves X) ℤ) (i : ℤ)

/-- Description of the first differential. One-forms are tested
by evaluation on probe tangents against horizontal covectors.
The sign from a cochain shift can be included in this embedding. -/
structure Leading where
  before : K.d (i - 1) i = 0
  zeroForms : K.X i ≅ (analytic F).sheaf
  oneForms : K.X (i + 1) ⟶ (tests F).sheaf
  faithful : Mono oneForms
  comm : K.d i (i + 1) ≫ oneForms = zeroForms.hom ≫ nabla F

namespace Leading

variable {F K i} (L : Leading F K i)

def into : (solutions F).sheaf ⟶ K.X i := inclusion F ≫ L.zeroForms.inv

instance : Mono L.into := by
  unfold into
  infer_instance

theorem kills : L.into ≫ K.d i (i + 1) = 0 := by
  have := L.faithful
  apply (cancel_mono L.oneForms).mp
  rw [Category.assoc, L.comm, into, Category.assoc, Iso.inv_hom_id_assoc, zero_comp, sequence]

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

def limit : IsLimit (KernelFork.ofι L.into L.kills) := by
  refine KernelFork.IsLimit.ofι' L.into L.kills fun f h => ?_
  have e : (f ≫ L.zeroForms.hom) ≫ nabla F = 0 := by
    rw [Category.assoc, ← L.comm, ← Category.assoc, h, zero_comp]
  refine ⟨lift _ e, ?_⟩
  rw [into, ← Category.assoc, lift_fac, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Horizontality computes degree `i` of any complex starting
with the connection, including `i = -dim X`. -/
def homology : K.homology i ≅ (solutions F).sheaf := by
  have hp : (ComplexShape.up ℤ).prev i = i - 1 :=
    ComplexShape.prev_eq' _ (show i - 1 + 1 = i from sub_add_cancel i 1)
  have hn : (ComplexShape.up ℤ).next i = i + 1 := ComplexShape.next_eq' _ rfl
  have := K.isIso_homologyπ (i - 1) i hp L.before
  exact (asIso (K.homologyπ i)).symm ≪≫
    (K.cyclesIsKernel i (i + 1) hn).conePointUniqueUpToIso L.limit

end Leading

end SharpPeriods.HodgeSheaf
