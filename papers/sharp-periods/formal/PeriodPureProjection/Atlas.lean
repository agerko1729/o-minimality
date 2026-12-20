module

public import PeriodPureProjection.Bases

@[expose] public section

/-! # The affine atlas and polarized cohomology for a projected curve -/

noncomputable section
open Set
open Function (Injective Surjective)
open scoped Classical
namespace SharpPeriods.PureProjection
open PureNormalization (Poly eval System)
open PureCurve (P L)
variable {I R:Type} [CommRing R] [Algebra ℂ R] (p:I→R) (i j:I)

open PureProj (patch join left right)
open SmoothProj (basic prod_basic)
open Koszul (Face prodAt)
variable [LinearOrder I]

open CategoryTheory AlgebraicGeometry Schemes
variable {p i j} [IsDomain R] (𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜]
    (a:∀i,p i∈𝒜 1) (b:Surjective (eval p)) (h:Direction p i j)

omit [LinearOrder I] [IsDomain R] in
include a b h in
theorem covered : PureProj.Covered 𝒜 p i j:=by
  have e:=SmoothProj.original_cover p 𝒜 a b
  intro z
  have hz : z ∈ ⨆ k, AlgebraicGeometry.Proj.basicOpen 𝒜 (p k) := by rw [e];trivial
  obtain ⟨k,hk⟩:=TopologicalSpace.Opens.mem_iSup.mp hz
  rw [AlgebraicGeometry.Proj.mem_basicOpen] at hk
  rw [AlgebraicGeometry.Proj.mem_basicOpen,AlgebraicGeometry.Proj.mem_basicOpen]
  by_contra! u
  exact hk (h.radical _ z.isPrime u.1 u.2 k)

def atlas : PureDuo.Two (PureProj.space 𝒜) (f p i j) (g p i j):=
  PureProj.asymmetric 𝒜 p (Proj.standard ℂ p 𝒜 a b) h.distinct (covered 𝒜 a b h)
    ⟨AlgEquiv.refl,AlgEquiv.refl,AlgEquiv.refl,AlgHom.ext fun _=>rfl,AlgHom.ext fun _=>rfl⟩

variable [Fintype I] {X Y:Space} (t:X⟶affine ℂ) (l:Y⟶X)
    [IsClosedImmersion l.left] [Smooth t.left] [Smooth (l ≫ t).left] [IsSeparated t.left]
    [CompactSpace X.left] [IsEmpty Y.left]
include a b h

theorem isomorphic (k:PureProj.space 𝒜≅X):
    ∃n, PurePolar.Realized t (DeligneCech.empty l) ∧ PureHyperHodge.Curve t l n:=by
  have:=PureCompact.projective 𝒜 p a b
  have:=PureCompact.subspace k.inv
  let _:=alg p i j
  let _:=alg p j i
  let _:=laur p i j
  have:=bind (PureProjection.a p i j)
  have:=bind (PureProjection.a p j i)
  have:=bind (c p i j)
  have:=h.side.1
  have:=h.flip.side.1
  have:=h.joint.1
  exact PureSerre.curve t l ((atlas 𝒜 a b h).ofIso k) h.bases.some

end SharpPeriods.PureProjection
