module

public import PeriodGeometricSingle.Cycle
public import PeriodAlgebraicBundleDiagram.Grade

@[expose] public section

/-!
# The graded class of a closed algebraic relative form
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricSingle

open AlgebraicBundleDiagram AlgebraicBundleSheet Hyperdescent.Single
open Diagram.System Cycles.Chains
open scoped AffineRings Schemes

open GeometricEvaluation
variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R]
open DeRham
attribute [local instance] AlgebraicBundleRelative.scalar
variable {k : ℕ} (ω : Omega K R k) (hω : d K R k ω = 0)

def form : (rings K R).rel.E := fun _ => Pi.single k ω

theorem here (i) : form ω i k = ω := Pi.single_eq_same _ _

theorem away (i) {j : ℕ} (e : j ≠ k) : form ω i j = 0 := Pi.single_eq_of_ne e _

include hω in
theorem closed : (rings K R).rel.d (form ω) = 0 := by
  let C := (rings K R).block
  have he : C.h (form ω) = 0 := by
    funext i
    rw [Block.horiz]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun e _ => e.elim0
  change C.d (form ω) + C.h (form ω) = 0
  rw [he]
  refine (add_zero (C.d (form ω))).trans ?_
  funext i
  rw [Block.vert]
  refine smul_eq_zero_of_right _ ?_
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change d K R n (form ω i n) = 0
    by_cases h : n = k
    · subst n;rw [here];exact hω
    · rw [away ω i h,map_zero]

def cocycle : (rings K R).rel.Z := ⟨form ω,closed ω hω⟩

theorem grade : (rings K R).grade.part k (form ω) = form ω := by
  funext i n
  rw [Rings.part]
  change (if n+0=k then form ω i n else 0) = _
  by_cases h : n=k
  · rw [Nat.add_zero,ite_eq_left h]
  · rw [Nat.add_zero,ite_eq_right h,away ω i h]

def deRhamClass : (rings K R).H k :=
  ⟨(rings K R).rel.cls (cocycle ω hω),((rings K R).grade.mem _ _).mpr (by
    rw [Grade.cls]
    exact congrArg _ (Subtype.ext (grade ω)))⟩

end SharpPeriods.GeometricSingle
