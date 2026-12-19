module

public import PeriodReducible.Decomposition
public import PeriodReducible.Truncated
public import PeriodFormalUnion.Theorem

@[expose] public section

/-!
# Intrinsic Gauss–Manin systems of reducible projective pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry AlgebraicPairs Embeddings SmoothProj.Closed

variable {K : Type} [Field K] [Algebra ℂ K] {m n : ℕ} {A : Covering m K}
  [∀ i, Algebra.FiniteType K (A.ring i)] (Q : Coframe.Coordinates ℂ K (Fin n))

theorem binary : Binary (Geometric (A := A) Q) := by
  rintro _ _ k ⟨U,rfl,h⟩ ⟨V,rfl,g⟩ f
  rw [← inter_eq,criterion] at f
  rw [← union_eq,criterion]
  exact FormalUnion.Support.origin Q U V k h g f

theorem initial (v w : Set (Points A)) (h : Geometric Q v 0) (g : Geometric Q w 0) :
    Geometric Q (v ∪ w) 0 := by
  obtain ⟨U,rfl,h⟩ := h
  obtain ⟨V,rfl,g⟩ := g
  rw [← union_eq,criterion]
  exact FormalUnion.Support.degree_zero Q U V h g

/-- Only intersections of at most `k+1` members matter. Their
representatives need not agree scheme-theoretically. -/
theorem finite {ι : Type} (U : FormalUnion.Support A) (k : ℕ)
    (s : Finset ι) (F : ι → Set (Points A)) (hs : s.Nonempty)
    (hu : s.sup F = locus U) (hf : Relevant s F (Geometric Q) k) :
    Mixed.Origin (Thickening.system Q U.variety k) := by
  have h := truncated s F (Geometric Q) (binary Q) (initial Q) k hs hf
  rwa [hu,criterion] at h

section Cover

open MvPolynomial SmoothProj

variable {R ι : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R] {𝒜 : ℕ → Submodule K R}
  [GradedRing 𝒜] {p : ι → R} {W : Member (AlgebraicGeometry.Proj 𝒜)}
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))
  [AlgebraicGeometry.Smooth (structureMap 𝒜)] (E : Decomposition (structureMap 𝒜) W)

/-- Smooth representatives for the closed intersections give geometric
origin of the actual completed de Rham connection, in every degree. -/
theorem geometric (k : ℕ) : Mixed.Origin (Thickening.system Q (complex u g E) k) := by
  have (i : Koszul.Face (common u g E).Dim) : Algebra.FiniteType K (Proj.chart K (common u g E).new i) :=
    Proj.chart_finite _ _ i
  exact E.conclusion (ambient u g E) (Proj.quotient K _) (Proj.localized K _) (standard u g E) Q (binary Q) k

end Cover

end SharpPeriods.Reducible
