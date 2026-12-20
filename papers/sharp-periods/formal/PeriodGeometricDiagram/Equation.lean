module

public import PeriodGeometricDiagram.Point
public import PeriodGeometricDiagram.Continuation
public import PeriodFreeConnection.Arithmetic

@[expose] public section

/-!
# The transported diagram period equation produces a derived-image comparison
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDiagram

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Schemes

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  {B : Rings K G} [Smooth (Schemes.affine K).hom]
  {P : GeometricPeriods.Pair (Schemes.affine K)}
  (L : Link B P.degree P.p P.i (spec K) univ)

open FreeConnection

variable {x y : Schemes.Point (space K)}

variable [Algebra.Smooth ℂ K] [∀ i,Algebra.Smooth K (B.R i)]
  (A : AlgebraicBundleCut.Ready B P.degree) (F : FormalConnection.Flat K (Fin A.r → K))

def Equation {k : ℕ} (T : AlgebraicBundleCut.Ready B k)
    (D : FormalConnection.Flat K (Fin T.r → K)) : Prop :=
  ∀ (O : Set (Schemes.Point (space K))), IsOpen O → ∀ c : ∀ s, cycles B k (read s),
    (∀ {x y} (γ : Path x y), (∀ t,γ t ∈ O) → Travel B k (γ.map continuous_read) (c x) (c y)) →
      Solves T.D D O (fun s => T.row (read s) (c s))

theorem Link.basis (h : Equation A F) : GeometricPeriods.Model.Basis P A.D F (L.row A) := by
  intro s b
  obtain ⟨c,O,hc,ho,hs,hf,hc'⟩ := local_cycles P.space P.degree P.stable (RelativeBetti.contracts_scheme _) s b
  refine ⟨c,O,hc,ho.mem_nhds hs,?_,hc'⟩
  exact h O ho (fun x => (L.point x).symm (c x)) (fun γ hγ => L.back γ _ _ (hf γ hγ))

variable (h : Equation A F)

def Link.image : GeometricPeriods.Image P := (L.basis A F h).image A.n

theorem Link.period (w : B.H P.degree) (s : Schemes.Point (space K)) (b : P.cycles s) :
    (L.image A F h).period (FreeConnection.section_ (GeometricDiagram.section_ A w)) s b =
      A.value (read s) w ((L.point s).symm b) :=
  ((L.basis A F h).global _ s b _).trans (GeometricDiagram.eval A w s _)

theorem Link.arithmetic [IsDomain K] (e : Arithmetic A.D F) :
    GeometricPeriods.arithmetic (L.image A F h) := e.global

end SharpPeriods.GeometricDiagram
