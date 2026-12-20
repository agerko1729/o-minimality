module

public import PeriodGeometricStrata.Transport
public import PeriodAlgebraicBundleDiagram

@[expose] public section

/-!
# Transport from a diagram of affine algebras to ordinary relative homology
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDiagram

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Schemes

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (B : Rings K G) (k : ℕ)

variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom]
  (p : X ⟶ S) (i : Y ⟶ X) (f : C(Pt K,Schemes.Point S))

abbrev cycles (u : Pt K) := (B.bundle.fiber u).Betti k

def Travel {u v : Pt K} (γ : Path u v) (b : cycles B k u) (c : cycles B k v) :=
  B.bundle.Travels γ k (((B.bundle.fiber u).identify k).symm b) (((B.bundle.fiber v).identify k).symm c)

/-- The path comparison is only needed above the indicated locus. -/
structure Link (U : Set (Pt K)) where
  homology : ∀ u, cycles B k u ≃ₗ[ℂ] Schemes.betti p i (f u) k
  travels : ∀ {u v} (γ : Path u v), (∀ t, γ t ∈ U) → ∀ b c,
    Travel B k γ b c ↔ Schemes.Travels p i k (γ.map f.continuous) (homology u b) (homology v c)

def points {K : Type} [CommRing K] [Algebra ℂ K] {S : Schemes.Space} (g : Schemes.affine K ⟶ S) :
    C(Pt K,Schemes.Point S) := ⟨fun u => Schemes.along g (Schemes.specMap u),
      (Schemes.continuous_along g).comp (Schemes.affineHomeo K).continuous⟩

def spec (K : Type) [CommRing K] [Algebra ℂ K] : C(Pt K,Schemes.Point (Schemes.affine K)) :=
  ⟨Schemes.specMap,(Schemes.affineHomeo K).continuous⟩

variable {B k p i f} {U : Set (Pt K)} (L : Link B k p i f U)

def Link.relabel (g : C(Pt K,Schemes.Point S)) (e : ∀ u,f u = g u) : Link B k p i g U where
  homology u := (L.homology u).trans (GeometricStrata.move p i k (e u))
  travels γ h b c := (L.travels γ h b c).trans (GeometricStrata.travel_congr p i k _ _ (e _) (e _) (fun t => e (γ t)) _ _)

variable [LocallyOfFiniteType (Schemes.affine K).hom] {g : Schemes.affine K ⟶ S}

def Link.change (L : Link B k p i (points g) U) :
    Link B k (Schemes.pr₂ p g) (Schemes.pullMap p g i) (spec K) U where
  homology u := (L.homology u).trans (GeometricStrata.lin p i k g (spec K u)).symm
  travels {u v} γ h b c := by
    let A := GeometricStrata.lin p i k g
    let δ := γ.map (spec K).continuous
    refine (L.travels γ h b c).trans (Iff.trans ?_ (Schemes.base_travels p i k g δ _ _).symm)
    change _ ↔ Schemes.Travels p i k (γ.map (points g).continuous)
      (A _ ((A _).symm (L.homology u b))) (A _ ((A _).symm (L.homology v c)))
    exact iff_of_eq (congrArg₂ (Schemes.Travels p i k (γ.map (points g).continuous))
      ((A _).apply_symm_apply _).symm ((A _).apply_symm_apply _).symm)

end SharpPeriods.GeometricDiagram
