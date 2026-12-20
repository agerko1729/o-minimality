module

public import PeriodPureCompact.Projective
public import PeriodPureProjective.Space
public import PeriodPureHyperScheme

@[expose] public section

/-! # Analytic compactness for standard projective schemes and closed subschemes. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry Topology
open scoped Classical
namespace SharpPeriods.PureCompact
open Schemes Koszul SmoothProj
open scoped AffineRings
variable {m : ℕ}

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℂ R]
    (𝒜 : ℕ → Submodule ℂ R) [GradedRing 𝒜] (p : ι→R)

theorem projective (u : ∀i,p i∈𝒜 1) (g : Surjective (MvPolynomial.aeval p : MvPolynomial ι ℂ →ₐ[ℂ] R)) :
    CompactSpace (Point (PureProj.space 𝒜)) := by
  let e := Fintype.equivFin ι
  refine compact (p ∘ e.symm) 𝒜 (fun i => u (e.symm i)) fun x => ?_
  obtain ⟨y,rfl⟩ := g x
  exact ⟨MvPolynomial.rename e y,by rw [MvPolynomial.aeval_rename,show (p ∘ e.symm) ∘ e = p by ext; simp]⟩

attribute [local instance] MvPolynomial.gradedAlgebra

instance space (m : ℕ) : CompactSpace (Point (PureProjective.scheme m)) :=
  projective _ _ (PureProjective.homogeneous m) (PureProjective.generate m)

instance curve {g} (H : PureHyperelliptic.Data g) : CompactSpace (Point (PureHyperScheme.scheme H)) :=
  projective _ _ (PureCone.homogeneous _) (PureCone.onto _)

structure Claims : Prop where
  graded : ∀ {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℂ R]
    (𝒜 : ℕ → Submodule ℂ R) [GradedRing 𝒜] (p : ι→R),
    (∀i,p i∈𝒜 1) → Surjective (MvPolynomial.aeval p : MvPolynomial ι ℂ →ₐ[ℂ] R) →
    CompactSpace (Point (PureProj.space 𝒜))
  closed : ∀{X : Space} {m : ℕ} (f : X ⟶ PureProjective.scheme m) [IsClosedImmersion f.left],
    CompactSpace (Point X)
  curve : ∀{g} (H : PureHyperelliptic.Data g),CompactSpace (Point (PureHyperScheme.scheme H))

theorem verified : Claims where
  graded := projective
  closed f _ := subspace f
  curve := curve
end SharpPeriods.PureCompact
