module

public import PeriodGeometricDiagram.Link
public import PeriodRelativeBettiTravel.Cartesian

@[expose] public section

/-!
# Pullback of a homology comparison to a smaller diagram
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

variable {T : Type} [CommRing T] [Algebra ℂ T]
  {B k p i f} {U : Set (Pt K)} (L : Link B k p i f U)
  {g : K →ₐ[ℂ] T} {D : Rings T G} {v : AlgebraicBundleBase.Morphism g B D}
  (h : v.Cartesian)

def cycleMap (k : ℕ) (x : Pt T) : cycles D k x ≃ₗ[ℂ] cycles B k (pre g x) :=
  LinearEquiv.ofBijective ((v.fiber x).betti k) ((h.fiber x).betti k)

theorem pulled {x y : Pt T} (γ : Path x y) (b : cycles D k x) (c : cycles D k y) :
    Travel D k γ b c ↔ Travel B k (γ.map (pre g).continuous) (cycleMap h k x b) (cycleMap h k y c) := by
  obtain ⟨u,rfl⟩ := ((D.bundle.fiber x).identify k).surjective b
  obtain ⟨w,rfl⟩ := ((D.bundle.fiber y).identify k).surjective c
  unfold Travel
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change _ ↔ B.bundle.Travels _ k
    (((B.bundle.fiber _).identify k).symm ((v.fiber x).betti k _))
    (((B.bundle.fiber _).identify k).symm ((v.fiber y).betti k _))
  rw [Diagram.System.Morphism.betti_apply,Diagram.System.Morphism.betti_apply,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact h.travels γ k u w

def Link.pull {W : Set (Pt T)} (e : MapsTo (pre g) W U) : Link D k p i (f.comp (pre g)) W where
  homology x := (cycleMap h k x).trans (L.homology _)
  travels γ b c d := (pulled h γ c d).trans (L.travels (γ.map (pre g).continuous) (fun t => e (b t)) _ _)

variable {j : Schemes.affine K ⟶ S} (L' : Link B k p i (points j) U)

def Link.restrict {W : Set (Pt T)} (e : MapsTo (pre g) W U) :
    Link D k p i (points (Schemes.specMap g ≫ j)) W :=
  (L'.pull h e).relabel _ fun y => by
    change Schemes.specMap (y.comp g) ≫ j = Schemes.specMap y ≫ (Schemes.specMap g ≫ j)
    rw [Schemes.spec_comp,Category.assoc]

end SharpPeriods.GeometricDiagram
