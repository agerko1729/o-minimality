module

public import PeriodMarkedScheme
public import PeriodDeligneLineExtension

@[expose] public section

/-!
# Intrinsic mixed Tate structure on the geometric cohomology of a relative line
-/

noncomputable section

namespace SharpPeriods.MarkedVariation

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]


open DeligneTate (flag weight)
variable (x : Pt B)

def graph (A : MarkedMotion.ArrayLog n m) :=
  (MarkedWeights.graph (model M) x A).map (read M x).toLinearMap

@[simp] theorem unshifted : graph M x 0=upper M x := by rw [graph,MarkedWeights.graph_zero]

theorem complements (A : MarkedMotion.ArrayLog n m) : IsCompl (bottom M x) (graph M x A) :=
  Submodule.isCompl_map (read M x) (MarkedWeights.complement (model M) x A)

theorem complementary : IsCompl (bottom M x) (upper M x) := unshifted M x ▸ complements M x 0

def mixed (A : MarkedMotion.ArrayLog n m) : DeligneGeometry.Mixed ((pair M).lattice.carrier x) :=
  DeligneTate.mixed _ _ ((pair M).lattice.full x) (defined M x 1) (complements M x A)

theorem graded (A : MarkedMotion.ArrayLog n m) : DeligneTate.graded (mixed M x A) :=
  (DeligneTate.iff_tate (mixed M x A)).mpr
    (DeligneTate.extension _ _ ((pair M).lattice.full x) (defined M x 1) (complements M x A))

theorem hodge (p : ℤ) : (mixed M x 0).F p=H M x p := by
  change flag (graph M x 0) p=H M x p
  rw [unshifted]
  rfl

theorem weights (A : MarkedMotion.ArrayLog n m) (k : ℤ) :
    (mixed M x A).W k=AdmissibleGraded.level (W M x) MarkedWeights.centers k := by
  change weight (bottom M x) k=_
  unfold weight AdmissibleGraded.level
  split_ifs with h g
  · exact (bot_unique (iSup₂_le fun i hi => by fin_cases i <;> simp [MarkedWeights.centers] at hi <;> omega)).symm
  · refine le_antisymm (le_iSup₂ (f:=fun i (_ : MarkedWeights.centers i≤k) => W M x i.succ) (0:Fin 2)
      (show 0≤k by omega)) (iSup₂_le fun i hi => ?_)
    fin_cases i
    · exact le_refl _
    change 2≤k at hi
    omega
  exact (top_unique (le_iSup₂ (f:=fun i (_ : MarkedWeights.centers i≤k) => W M x i.succ) (1:Fin 2)
    (show 2≤k by omega))).symm


end SharpPeriods.MarkedVariation
