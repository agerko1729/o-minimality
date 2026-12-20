module

public import PeriodPerverseMorphisms.Subbundles
public import PeriodPerverseMorphisms.Induced

@[expose] public section

/-!
# The specified weight and Hodge filtrations on a smooth perverse realization
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d)

open TopologicalSpace Opposite RelativeBetti.Coefficients
local notation "T" => RelativeBetti.Image.space S
local notation "R₀" => RelativeBetti.Rational.forget T
variable {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U)
variable (f : arrow A B) (g : higher P ⟶ higher Q)
variable {l : ℕ} {k : ℕ → ℤ}

structure Flags (l : ℕ) (k : ℕ → ℤ) where
  depth : Fin l → ℕ
  steps : Bifiltered A.image.F depth
  graded : Hodge.Decomposition.Graded A.image.identify steps
  rational : RationalHodge.RationalData (MixedComparison.data graded)
  indexed : MixedStrictness.Indexed A.image steps k

variable {A B} (H : Flags A l k) (J : Flags B l k)

def Flags.system : MixedStrictness.System P l k :=
  ⟨A.image,H.depth,H.steps,H.graded,H.rational,H.indexed⟩

def Algebraic := (∀ i, Into A B f (H.steps.W i) (J.steps.W i)) ∧
  ∀ p, Into A B f (H.steps.G p) (J.steps.G p)

def Preserves := (∀ x i, MapsTo (response g x) (H.system.weight x i) (J.system.weight x i)) ∧
  ∀ x p, MapsTo (response g x) (H.system.hodge x p) (J.system.hodge x p)

theorem algebraic_iff (c : Compares A B f (qMap P Q d g)) : Algebraic f H J ↔ Preserves g H J :=
  ⟨fun h => ⟨fun x i => (induced _ _ _ _ _ _ c).mp (h.1 i) x,fun x p => (induced _ _ _ _ _ _ c).mp (h.2 p) x⟩,
    fun h => ⟨fun i => (induced _ _ _ _ _ _ c).mpr (fun x => h.1 x i),
      fun p => (induced _ _ _ _ _ _ c).mpr (fun x => h.2 x p)⟩⟩

theorem filtered (c : Compares A B f (qMap P Q d g)) (h : Preserves g H J) (x : Schemes.Point S) :
    MixedStrictness.Filtered H.system J.system x x (response g x) := by
  refine ⟨?_,h.1 x,h.2 x⟩
  rw [← responds A B f g x c]
  exact rational _ _ _ (rational_of _ _ _ c) x

abbrev Flags.fiber (x : Schemes.Point S) (i : Fin l) (p : ℤ) :=
  (H.system.induced i p).space A.image.identify x

theorem indices (x : Schemes.Point S) (i : Fin l) (p : ℤ) :
    H.fiber x i p = level (H.system.opposed x) i.val p := by
  change (H.steps.H i (MixedStrictness.index _ _ _ _)).space A.image.identify x =
    MixedStrictness.steps A.image H.steps x i.castSucc.val ⊔
      (MixedStrictness.steps A.image H.steps x i.succ.val ⊓ MixedStrictness.F _ _ _ _)
  rw [MixedStrictness.steps_eq,MixedStrictness.steps_eq]
  exact MixedStrictness.fiber _ _ H.graded _ _ _

end SharpPeriods.PerverseMorphisms
