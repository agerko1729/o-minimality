module

public import PeriodAlgebraicBundleOrdinary
public import PeriodPureForms.Filtration
public import PeriodPureSubcover.Filters

@[expose] public section

/-! # Truncation on zero-ideal Čech cochains and ordinary relative forms -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCech
open AlgebraicBundleCech PureForms PureSubcover Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
  (A : AlgebraicPairs.Covering m K)
  [∀i, Algebra ℂ (A.ring i)] [∀i, IsScalarTower ℂ K (A.ring i)]
  (ha : Plain A) {k : ℕ}

open DeRham AlgebraicBundleOrdinary
include ha

theorem ordinary_bijective : Bijective (ordinary A) :=
  ⟨(AlgebraicBundleOrdinary.left A ha).injective,(AlgebraicBundleOrdinary.right A ha).surjective⟩

theorem ordinary_zero : ordinary A 0 = 0 := by
  funext i n
  exact zero A ha _ n i rfl

theorem coord (x : A.cochains.Cochain) (i n) : ordinary A x i n = 0 ↔ x n i = 0 := by
  refine ⟨fun h => ?_,zero A ha x n i⟩
  rw [← AlgebraicBundleOrdinary.left A ha x]
  change AdicCompletion.of _ _ _ = 0
  rw [h,map_zero]

theorem ordinary_degree (x : A.cochains.Cochain) :
    (rings A).grade.part k (ordinary A x) = ordinary A x ↔ x ∈ A.cochains.grade k := by
  constructor
  · intro h n i hij
    apply (coord A ha x i n).mp
    rw [← h,AlgebraicBundleDiagram.Rings.part,ite_eq_right hij]
  intro h
  funext i n
  rw [AlgebraicBundleDiagram.Rings.part]
  split
  · rfl
  exact (zero A ha x n i (h n i ‹_›)).symm

theorem ordinary_step (x : A.cochains.Cochain) (j : ℤ) :
    ordinary A x ∈ forms (rings A) j ↔ Leray.Above A j.toNat x := by
  constructor
  · intro h n e
    funext i
    exact (coord A ha x i n).mp (h i n (by omega))
  intro h i n e
  exact zero A ha x n i (congrFun (h n (by omega)) i)

theorem derivative (x : A.cochains.Cochain) :
    ordinary A (A.cochains.D x) = (rings A).rel.d (ordinary A x) :=
  (congrArg _ (A.cochains.D_eq x)).trans (chain A ha x)

theorem complete_cycle (z : (rings A).rel.Z) (hz : (rings A).grade.part k z.val = z.val) :
    complete A z.val ∈ A.cochains.cycles k := by
  refine ⟨(ordinary_degree A ha _).mp ?_,(ordinary_bijective A ha).1 ?_⟩
  · rw [AlgebraicBundleOrdinary.right A ha]; exact hz
  rw [derivative A ha,ordinary_zero A ha,AlgebraicBundleOrdinary.right A ha]
  exact z.prop

end SharpPeriods.PureCech
