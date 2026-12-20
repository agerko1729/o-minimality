module

public import PeriodPerverseMorphisms.Intrinsic

@[expose] public section

/-!
# Compatibility with algebraic subbundles detected on the Betti fibers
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

theorem on_section {O : S.left.Opens} (s : Γ(A.M,O)) (x : Schemes.Point S) :
    onBetti A B f x (A.image.identify.sectionClass s x) = B.image.identify.sectionClass (Map.app f.val O s) x := by
  change (B.image.identify.toDR x).symm (Map.fiber f.val x
    (A.image.identify.toDR x ((A.image.identify.toDR x).symm (sectionValue s x)))) =
    (B.image.identify.toDR x).symm (sectionValue (Map.app f.val O s) x)
  exact congrArg (B.image.identify.toDR x).symm
    ((congrArg (Map.fiber f.val x) ((A.image.identify.toDR x).apply_symm_apply _)).trans (Map.section_fiber _ _ _))

variable (X : Part A.M) (Y : Part B.M)

def Into := ∀ U, MapsTo (Map.app f.val U) (Map.app X.i U).range (Map.app Y.i U).range

theorem into_iff : Into A B f X Y ↔
    ∀ x, MapsTo (onBetti A B f x) (X.space A.image.identify x) (Y.space B.image.identify x) := by
  constructor
  · intro h x v hv
    obtain ⟨C,hc,⟨E⟩⟩ := HodgeBundles.Flat.joint A.M X.N x
    obtain ⟨a,ha,rfl⟩ := MixedStrictness.sections A.image x C.U hc X E v hv
    change onBetti A B f x (A.image.identify.sectionClass a x) ∈ Y.space B.image.identify x
    exact (on_section A B f a x).symm ▸ (MixedComparison.flag_iff B.image Y _).mp (h C.U.val ha) x hc
  intro h U v hv
  apply (MixedComparison.flag_iff B.image Y _).mpr
  intro x hx
  rw [← on_section A B f]
  exact h x ((MixedComparison.flag_iff A.image X v).mp hv x hx)

theorem induced (h : Compares A B f (qMap P Q d g)) : Into A B f X Y ↔
    ∀ x, MapsTo (response g x) (X.space A.image.identify x) (Y.space B.image.identify x) := by
  rw [into_iff]
  simp only [responds _ _ _ _ _ h]

end SharpPeriods.PerverseMorphisms
