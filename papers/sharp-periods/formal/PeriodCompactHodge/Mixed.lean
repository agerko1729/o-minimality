module

public import PeriodCompactHodge.Strip
public import PeriodDeligneProjectiveVariation

@[expose] public section

/-!
# Intrinsic relative structures on a family compared with the fixed space
-/

noncomputable section

namespace SharpPeriods.CompactHodge

open Set Function Filter CategoryTheory AlgebraicGeometry PureCup
open Schemes (Space Point along affine)
open DeligneTerms (Pure)
open DeligneCech (points)
open DeligneRational (dual)
open DeligneMarked (Mark mixed)
open DelignePureAbsolute (absolute)
open RelativePotential (Gives)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable (X : Space) [Pure X] {U : Mark X} (t : U.Finite)


open GeometricPeriods (Pair)
open CompactRows (first)
open CompactMotion (Marking)
open DeligneStrata (Structure)
attribute [local instance] hausdorff
variable {X} {S : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
  (L : Marking P.space (points X) n)

def Isomorphism := ∀ x,IsIso ((RelativeBetti.integral 1).map (L.fiber x))

variable (h : Isomorphism L) (x : Point S)
abbrev fiber := DeligneExcision.dual (L.fiber x) 1 (h x)
abbrev exactL := DeligneExcision.exact_lattice (L.fiber x) 1 (h x)
abbrev original := mixed (L.finite x) 1
def family : Structure (first P) := fun x => DeligneTransport.identify (fiber L h x).symm (original L x)
  (DeligneTransport.back (fiber L h x) (exactL L h x))

def Intrinsic (M : Structure (first P)) :=
  ∀ x,(original L x).Maps (M x) (RelativeBetti.pull 1 (L.fiber x))

theorem intrinsic : Intrinsic L (family L h) := by
  intro y
  let e := (fiber L h y).symm
  let a := DeligneTransport.back (fiber L h y) (exactL L h y)
  exact DeligneTransport.inverse e (family L h y).full (RationalHodge.agrees_fractions e a) (original L y)

theorem steps (M : Structure (first P)) (k : Intrinsic L M) (p : ℤ) :
    ((original L x).F p).map (fiber L h x).toLinearMap=(M x).F p ∧
    ((original L x).W p).map (fiber L h x).toLinearMap=(M x).W p :=
  (k x).identifies (fiber L h x).surjective p

theorem independent (M : Structure (first P)) (k : Intrinsic L M) : M=family L h := by
  funext x
  refine DeligneGeometry.Mixed.independent ?_ ?_
  · exact fun i => ((steps L h x _ k i).2.symm.trans (steps L h x _ (intrinsic L h) i).2).le
  exact fun i => ((steps L h x _ k i).1.symm.trans (steps L h x _ (intrinsic L h) i).1).le

theorem effective : DeligneEffective.Effective (family L h x) := by
  have j := DeligneExceptional.marked_effective (L.finite x) 1
  constructor
  · rw [←(steps L h x _ (intrinsic L h) (-1)).2,j.negative,Submodule.map_bot]
  rw [←(steps L h x _ (intrinsic L h) 0).1,j.zero,Submodule.map_top,LinearEquiv.range]

theorem two : (family L h x).W 0=(L.shift x).range ∧ (family L h x).W 1=⊤ := by
  have j := weights X (L.finite x)
  constructor
  · rw [←(steps L h x _ (intrinsic L h) 0).2,j.1,CompactMotion.Marking.shift,
       LinearMap.range_comp,L.label_range]
    rfl
  rw [←(steps L h x _ (intrinsic L h) 1).2,j.2,Submodule.map_top,LinearEquiv.range]

end SharpPeriods.CompactHodge
