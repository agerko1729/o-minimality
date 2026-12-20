module

public import PeriodLogarithmicRows.Extension

@[expose] public section

/-!
# The invertible matrix of convergent germs after untwisting
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


open BoundaryLattice (Matches Sq)
open CurveTest.DiscGerm
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ} (e : Slots r m n) {f : MarkedDisc.Data n m} (p : MarkedDisc.Parts f)

def regularLog := step e (fun i j => ofAnalytic (p i j).holomorphic)

theorem regular_unit : IsUnit (regularLog e p) := unit _ _

theorem regular_rep : Matches ((regularLog e p).map inc) (fun z => step e (p.regular z)) := by
  intro i j
  change Rep (inc ((1:Sq O r) i j+lower e _ i j)) (fun z => (1:Sq ℂ r) i j+lower e (p.regular z) i j)
  rw [map_add]
  refine Rep.add ?_ ?_
  · by_cases h : i=j <;> simp [Matrix.one_apply,h,Rep.zero,Rep.one]
  unfold lower
  cases e i <;> cases e j <;> simp only [MarkedLattice.entries,map_zero]
  all_goals first | exact Rep.zero | exact Rep.analytic (p _ _).holomorphic

def holomorphic (V : Sq ℂ r) := regularLog e p*V.map HolomorphicGerm.constant

theorem holomorphic_unit {V : Sq ℂ r} (h : IsUnit V) : IsUnit (holomorphic e p V) :=
  (regular_unit e p).mul (h.map (HolomorphicGerm.constant (n:=1)).mapMatrix)

theorem holomorphic_rep (V : Sq ℂ r) :
    Matches ((holomorphic e p V).map inc) (fun z => step e (p.regular z)*V) := by
  rw [holomorphic,Matrix.map_mul]
  exact (regular_rep e p).mul (Matches.const V)


end SharpPeriods.LogarithmicRows
