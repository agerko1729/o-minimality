module

public import PeriodMarkedScheme.Pair
public import PeriodMarkedLattice
public import PeriodBettiModel
public import PeriodAdmissibleBetti

@[expose] public section

/-!
# The geometric weight and logarithmic steps and their transport
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


variable [Smooth (affine B).hom]
open RelativeBetti.Monodromy (forms)
open MarkedWeights (centers)
abbrev V (x : Pt B) := MixedComparison.V (pair M) x

abbrev bottom (x : Pt B) := (MarkedWeights.bottom (model M) x).map (read M x).toLinearMap
abbrev upper (x : Pt B) := (MarkedWeights.top (model M) x).map (read M x).toLinearMap

def W : AdmissibleBetti.Filtration (pair M) 2 := fun x => ![⊥,bottom M x,⊤]
def H (x : Pt B) (p : ℤ) : Submodule ℂ (V M x) :=
  if p≤0 then ⊤ else if p=1 then upper M x else ⊥

theorem transport {x y : Pt B} (γ : Path x y) :
    (bottom M x).map (forms (pair M) γ).toLinearMap=bottom M y := by
  have h : (forms (pair M) γ).toLinearMap.comp (read M x).toLinearMap=
      (read M y).toLinearMap.comp ((model M).move γ).toLinearMap :=
    LinearMap.ext (natural M γ)
  rw [bottom,← Submodule.map_comp,h,Submodule.map_comp,MarkedWeights.parallel]

theorem parallel (i : Fin 3) :
    Hodge.Parallel (pair M).germs (fun x v => v∈W M x i) := by
  refine BettiModel.parallel _ _ (pair M).stable (RelativeBetti.contracts_scheme (affine B)).joins _ ?_
  intro x y γ v
  change forms (pair M) γ v∈W M y i ↔ v∈W M x i
  fin_cases i
  · simp [W]
  · change forms (pair M) γ v∈bottom M y ↔ v∈bottom M x
    rw [← transport M γ,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  simp [W]

theorem increases (x : Pt B) : Monotone (W M x) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [W] at *


end SharpPeriods.MarkedScheme
