module

public import PeriodReducible.Pieces
public import PeriodReducible.Theorem

@[expose] public section

/-!
# Singular pairs without joint intersections of the two decompositions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry AlgebraicPairs SmoothProj.Closed

open scoped Classical

namespace Independent

variable {K : Type} [Field K]

section Sets

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} {V : Member X} {d : ℕ} (E : Independent f d V)
  [Algebra ℂ K] {m : ℕ} {R : Koszul.Face (Fin m) → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] [∀ i, Algebra.FiniteType K (R i)]
  {T : Sheaves.Space K R} (D : Atlas T X) (hq : T.Quotient) (hl : T.Localized)
  (he : ∀ s, (E.member s).Standard D) {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n))

include E hq hl he in
theorem layer (i : Fin 2) (b : Bool) (k : ℕ) (hk : k ≤ d) :
    Geometric Q (position D ⁻¹' layers b (Set.range (V.f i))) k := by
  let C := E.part i
  let p := fun j => position D ⁻¹' C.side b j
  have hu : Finset.univ.sup p = position D ⁻¹' layers b (Set.range (V.f i)) := by
    rw [← C.union,← union_inverse]
  rw [← hu]
  apply truncated Finset.univ p (Geometric Q) (binary Q) (initial Q) k Finset.univ_nonempty
  intro s _ hn hc
  let w : C.Face := ⟨s,hn,hc.trans (Nat.add_le_add_right hk 1)⟩
  have hw : s.inf p = locus ((C.member b w).support D) := by
    rw [supported,C.member_eq,← intersection_inverse]
  rw [hw,criterion]
  exact (C.member b w).origin D hq hl (he ⟨i,b,w⟩) Q _

include E hq hl he in
/-- The pair is the union of the unmarked first member and the
diagonal of the marking. Their intersection is the unmarked second
member. This avoids all cross intersections. -/
theorem conclusion (k : ℕ) (hk : k ≤ d) :
    Mixed.Origin (Thickening.system Q (V.diagram D) k) := by
  let A := layers false (Set.range (V.f 0))
  let B := layers true (Set.range (V.f 1))
  have h := E.layer D hq hl he Q 0 false k hk
  have g := E.layer D hq hl he Q 1 true k hk
  have t := E.layer D hq hl he Q 1 false (k-1) ((Nat.sub_le ..).trans hk)
  rw [← separate_inter V,preimage_inter] at t
  have a := binary Q (position D ⁻¹' A) (position D ⁻¹' B) k h g t
  rw [← preimage_union,show A ∪ B = V.set from separate_union V,← supported,criterion] at a
  exact (FormalComparison.quotient Q _ k (V.support D).variety.closed_quotient).mp a

end Sets

section Cover

open MvPolynomial SmoothProj

variable {R ι : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R] {𝒜 : ℕ → Submodule K R}
  [GradedRing 𝒜] {p : ι → R} {W : Member (AlgebraicGeometry.Proj 𝒜)}
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))
  [AlgebraicGeometry.Smooth (structureMap 𝒜)] {d : ℕ} (E : Independent (structureMap 𝒜) d W)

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

variable [Algebra ℂ K] {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n))

theorem geometric (k : ℕ) (hk : k ≤ d) :
    Mixed.Origin (Thickening.system Q (complex u g E) k) := by
  have (i : Koszul.Face (common u g E).Dim) : Algebra.FiniteType K (Proj.chart K (common u g E).new i) :=
    Proj.chart_finite _ _ i
  exact E.conclusion (ambient u g E) (Proj.quotient K _) (Proj.localized K _) (standard u g E) Q k hk

end Cover

end Independent

end SharpPeriods.Reducible
