module

public import PeriodGeometricIntegrals.Restriction
public import PeriodGeometricIntegrals.Partition

@[expose] public section

/-!
# One diagram simultaneously realizes all transported periods of an algebraic section
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricStrata AlgebraicBundle
open AlgebraicBundleSheet RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry AffineRings
variable {Y : Schemes.Space} [Smooth Y.hom] {P : Pair Y} (D : Image P)
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] [IsDomain K]
  [Smooth (Schemes.affine K).hom] (j : Schemes.affine K ⟶ Y)
  (h : Supports P.p P.i (range j.left)) (B : GeometricDirect.Basis P.p P.i P.degree j)
variable {U : Y.left.Opens} (a : Γ(D.M,U))

open GeometricDiagram
variable (A : Emb K)

def Presents (Q : Hartshorne.Presentation A.dim) : Prop :=
  ∃ t : ∀ x, P.cycles (points j x) → (Q.bundle.fiber (A.store x)).H Q.degree,
    (∀ x, A.store x ∈ Q.used) ∧
    (∀ x b, Q.pairing.value (A.store x) (t x b) = D.period a (points j x) b) ∧
    ∀ {x y} (γ : Path x y) b c, P.Travels (γ.map (points j).continuous) b c →
      Q.bundle.Travels (γ.map A.continuous_store) Q.degree (t x b) (t y c)

include h B in
theorem compare (hD : GeometricComparison.regular D) (hj : ⊤ ≤ j.left ⁻¹ᵁ U) :
    ∃ (Q : Hartshorne.Presentation A.dim) (d : ℕ), (∀ N, d ≤ N → Q.Bounded N) ∧ Presents D j a A Q := by
  obtain ⟨v,hv⟩ := class_on_model D j h B a hD hj
  have each (i) : Algebra.FiniteType ℂ (B.ring.R i) :=
    Algebra.FiniteType.trans (S := K) inferInstance inferInstance
  obtain ⟨Q,d,hd,t,hq,eq,e⟩ := exists_diagram B.ring A _ B.deRham v
    ⟨fun i => @AffineRings.affine _ _ _ (each i)⟩
  let L := B.betti.homology
  refine ⟨Q,d,hd,fun x b => t x ((L x).symm b),hq,?_,?_⟩
  · intro x b
    exact (eq x _).trans ((hv x _).trans (congrArg (D.period a _) ((L x).apply_symm_apply b)))
  · intro x y γ b c hc
    apply e γ
    apply (B.betti.travels γ (fun _ => mem_univ _) _ _).mpr
    exact (congrArg₂ (P.Travels _) ((L x).apply_symm_apply b) ((L y).apply_symm_apply c)).mpr hc

end SharpPeriods.GeometricIntegrals
