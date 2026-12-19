module

public import PeriodReducible.ClosedSupports
public import PeriodReducible.Intersections
public import PeriodProj.Finiteness

@[expose] public section

/-!
# Geometric decompositions of singular closed pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry AlgebraicPairs SmoothProj.Closed

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K)) (V : Member X)

/-- Set-theoretic hypotheses on the original projective scheme.
All nonempty lists of components must have smooth representatives
for their intersections. These may be the empty scheme. -/
structure Decomposition where
  Label : Type
  finite : Fintype Label
  someLabel : Nonempty Label
  piece : Label → Set (Fin 2 × X)
  covers : Finset.univ.sup piece = V.set
  faces : ∀ s : Finset Label, s.Nonempty → ∃ W : Member X,
    W.set = s.inf piece ∧ ∀ i, AlgebraicGeometry.Smooth (W.f i ≫ f)

attribute [instance] Decomposition.finite Decomposition.someLabel

namespace Decomposition

variable {f V} (E : Decomposition f V)

abbrev Face := {s : Finset E.Label // s.Nonempty}

def member (s : E.Face) := (E.faces s.val s.prop).choose

theorem member_eq (s : E.Face) : (E.member s).set = s.val.inf E.piece :=
  (E.faces s.val s.prop).choose_spec.1

abbrev Family := E.Face × Fin 2

def source (t : E.Family) := (E.member t.1).Y t.2

def arrow (t : E.Family) : E.source t ⟶ X := (E.member t.1).f t.2

instance (t : E.Family) : IsClosedImmersion (E.arrow t) := (E.member t.1).closed t.2
instance (t : E.Family) : AlgebraicGeometry.Smooth (E.arrow t ≫ f) :=
  (E.faces t.1.val t.1.prop).choose_spec.2 t.2

variable [Algebra ℂ K] {m : ℕ} {R : Koszul.Face (Fin m) → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] [∀ i, Algebra.FiniteType K (R i)]
  {T : Sheaves.Space K R} (D : Atlas T X) (hq : T.Quotient) (hl : T.Localized)
  (he : ∀ s, (E.member s).Standard D) {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n))

include E hq hl he in
theorem conclusion (h : Binary (Geometric (A := ground T) Q)) (k : ℕ) :
    Mixed.Origin (Thickening.system Q (V.diagram D) k) := by
  let p := fun i => position D ⁻¹' E.piece i
  have hu : Finset.univ.sup p = locus (V.support D) := by
    rw [supported,← E.covers,← union_inverse]
  have hf : Faces Finset.univ p (Geometric Q) k := by
    intro s _ hn
    let w : E.Face := ⟨s,hn⟩
    have hw : s.inf p = locus ((E.member w).support D) := by
      rw [supported,E.member_eq,← intersection_inverse]
    rw [hw,criterion]
    exact (E.member w).origin D hq hl (he w) Q _
  have ha := unions Finset.univ p (Geometric Q) h k Finset.univ_nonempty hf
  rw [hu,criterion] at ha
  exact (FormalComparison.quotient Q _ k (V.support D).variety.closed_quotient).mp ha

end Decomposition

section Cover

open MvPolynomial SmoothProj

variable {R ι : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R] {𝒜 : ℕ → Submodule K R}
  [GradedRing 𝒜] {p : ι → R} {W : Member (AlgebraicGeometry.Proj 𝒜)}
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))
  [AlgebraicGeometry.Smooth (structureMap 𝒜)] (E : Decomposition (structureMap 𝒜) W)

def common := (adapted_exists (Proj.standard K p 𝒜 u g) E.arrow).choose

def ambient := Closed.atlas (Proj.standard K p 𝒜 u g) (common u g E)

theorem standard (s : E.Face) : (E.member s).Standard (ambient u g E) :=
  fun i t => Closed.standard _ _ E.arrow (adapted_exists (Proj.standard K p 𝒜 u g) E.arrow).choose_spec (s,i) t

def affineCover (i : Fin 2) : (W.Y i).AffineOpenCover :=
  Closed.affineCover (Proj.standard K p 𝒜 u g) (common u g E) (W.f i) u g

abbrev complex := W.diagram (ambient u g E)

instance (j : Cech.Index _) : Algebra.FiniteType K ((complex u g E).ring j) := by
  have (i : Koszul.Face (common u g E).Dim) : Algebra.FiniteType K (Proj.chart K (common u g E).new i) :=
    Proj.chart_finite _ _ i
  infer_instance

end Cover

end SharpPeriods.Reducible
