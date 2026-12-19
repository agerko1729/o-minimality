module

public import PeriodGenericCover.Geometric
public import PeriodGenericCover.Degree
public import PeriodGenericCover.Diagonal
public import PeriodGenericCover.RelativeOpens

@[expose] public section

/-!
# Geometric origin for singular projective arrangements on every affine cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair SmoothProj MvPolynomial

variable {K : Type} [Field K] {R ι : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R]
  {𝒜 : ℕ → Submodule K R} [GradedRing 𝒜] {p : ι → R} (V : Member (AlgebraicGeometry.Proj 𝒜))
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))
  [AlgebraicGeometry.Smooth (structureMap 𝒜)] [Algebra ℂ K] {l n : ℕ}
  (F : Fin 2 → Arrangement (structureMap 𝒜)) (hs : ∀ i, Built (F i).good (Set.range (V.f i)))
  {U : Opens (AlgebraicGeometry.Proj 𝒜) l} (hc : Covers V U)
  (B : Covering l K) [∀ i, Algebra.FiniteType K (B.ring i)]
  (D : Realizes (structureMap 𝒜) V U B) (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ)

include u g hc D in
/-- The two tests are in degrees `k` and `k-1` respectively.
In degree zero the closed marking can be arbitrary. -/
theorem origin (hV : Eligible (structureMap 𝒜) V k) : Mixed.Origin (Thickening.system Q B k) := by
  let H := Proj.standard K p 𝒜 u g
  let Z := diagonal (𝟙 (AlgebraicGeometry.Proj 𝒜))
  have hz (i : Fin 2) : AlgebraicGeometry.Smooth (Z.f i ≫ structureMap 𝒜) := by
    change AlgebraicGeometry.Smooth (𝟙 _ ≫ structureMap 𝒜)
    rw [Category.id_comp]
    infer_instance
  let C := Independent.common u g (single Z 0 hz)
  have (i : Koszul.Face C.Dim) : Algebra.FiniteType K (Proj.chart K C.new i) :=
    Proj.chart_finite _ _ i
  let A := Closed.atlas H C
  have h : Good A Q (structureMap 𝒜) := by
    intro W hw j
    exact geometric W u g (single W j hw) (affine H C) (covers W C u g) (W.diagram A)
      (projective W H C) Q j le_rfl
  let W := diagonal (V.f 1)
  have hW := diagonal_origin (B := W.diagram A) (V.f 1) (projective W H C) k (covers W C u g) Q
  have v := degree A Q h V k hV hW
  have (i : Fin 2) : Scheme.IsSeparated (V.Y i) := by
    constructor
    rw [show Limits.terminal.from (V.Y i) = V.f i ≫ Limits.terminal.from _ from Limits.terminal.hom_ext ..]
    infer_instance
  have e := independent (A := V.diagram A) (projective V H C) D (covers V C u g) hc k
  exact (e.origin Q).mp v

include u g F hs hc D in
/-- Intersections of smooth supports may themselves be singular.
They need only be finite unions of smooth supports in the same
arrangement. The two arrangements are independent. -/
theorem structured : Mixed.Origin (Thickening.system Q B k) :=
  origin V u g hc B D Q k ⟨.inr ⟨F 0,hs 0⟩,fun _ => .inr ⟨F 1,hs 1⟩⟩

end SharpPeriods.GenericCover
