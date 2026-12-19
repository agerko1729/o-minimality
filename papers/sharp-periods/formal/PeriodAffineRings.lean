module

public import PeriodAffineRings.AffineClass
public import PeriodHartshorne

@[expose] public section

/-!
# Periods of formal de Rham classes on affine diagrams

The fibers are the complex points annihilating each
ideal, over the specified complex point of the base.
Each algebraic class induces an intrinsic pairing on
their total singular homology.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN SharpLN.Filtration Set SharpPeriods.Hartshorne

namespace SharpPeriods.AffineRings

def Consequences {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K]
    {R : Algebras G K} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    (E : Layout R) (hw : Constant R) (hc : R.Cancel) : Prop :=
  (∀ (Y : Type) [TopologicalSpace Y] (p : Y → E.base.Ambient), (E.bundle.pull p (E.joint p)).Cancel) ∧
  ∀ k (c : R.Cohomology k),
    (∀ t, ∃! v : (E.bundle.fiber t).H k → ℂ, Evaluates (E.geometry hw hc k) (E.realize hw) c t v) ∧
    (∀ t, Evaluates (E.geometry hw hc k) (E.realize hw) c t ((E.pairing hw hc c).value t)) ∧
    (∀ b m N r (Z : Diagram.Branch b E.base.dim m N r), Z.pairing = E.pairing hw hc c →
      ∀ L : Assignment, Converse.Integrals L → Converse.Def L Z.graph) ∧
    ∃ d, ∀ b m N r (Z : Diagram.Branch b E.base.dim m N r),
      Z.pairing = E.pairing hw hc c → Z.Price (Counts.upper 582 (max N d))

theorem consequences {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K]
    {R : Algebras G K} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    (E : Layout R) (hw : Constant R) (hc : R.Cancel) : Consequences E hw hc :=
  ⟨fun _ _ p => E.pull_cancel hw hc p,fun _ c =>
    ⟨E.unique hw hc c,E.evaluates hw hc c,fun _ _ _ _ _ he _ hL => E.definable hw hc c he hL,
      E.uniform hw hc c⟩⟩

def Claims : Prop :=
  (∀ (A : Type) [CommRing A] [Algebra ℂ A] (E : Affine A) (I : Ideal A) (x : E.Ambient),
    x ∈ E.locus I ↔ ∃ f : A →ₐ[ℂ] ℂ, I ≤ RingHom.ker f.toRingHom ∧ E.store f = x) ∧
  ∀ (G : Diagram.Shape) (K : Type) [CommRing K] [Algebra ℂ K] [Nontrivial K]
    (R : Algebras G K) [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    [Algebra.FiniteType ℂ K] [∀ i, Algebra.FiniteType ℂ (R.ring i)]
    (hw : Constant R) (hc : R.Cancel), Consequences (layout R) hw hc

theorem verified : Claims :=
  ⟨fun _ _ _ E _ _ => E.locus_iff,fun _ _ _ _ _ R _ _ _ _ hw hc => consequences (layout R) hw hc⟩

end SharpPeriods.AffineRings